import Enumeration
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# From binary integers to polynomials over the two-element field

The finite Euclidean routine in `Enumeration` returns an explicit failure
value at its fuel limit. Every successful return preserves all the common
divisors, with respect to the ordinary mathlib divisibility relation.
-/

namespace EvenZ

open Polynomial

abbrev BinaryPoly := Polynomial (ZMod 2)

/-- Coefficient of degree `i` represented by the natural number `a`. -/
def bitCoeff (a i : Nat) : ZMod 2 := if a.testBit i then 1 else 0

/-- The genuine polynomial whose coefficients are the binary digits of `a`. -/
noncomputable def decode (a : Nat) : BinaryPoly :=
  Polynomial.ofFinsupp (Finsupp.onFinset (Finset.range (a + 1)) (bitCoeff a) (by
    intro i hi
    rw [Finset.mem_range]
    by_contra hn
    have hia : a < i := by omega
    have hf := Nat.testBit_lt_two_pow (Nat.lt_trans hia (Nat.lt_two_pow_self (n := i)))
    exact hi (by simp [bitCoeff, hf])))

theorem coeff_decode (a i : Nat) : (decode a).coeff i = bitCoeff a i := rfl

@[simp] theorem decode_zero : decode 0 = 0 := by
  ext i
  simp [coeff_decode, bitCoeff]

@[simp] theorem decode_one : decode 1 = 1 := by
  ext i
  cases i with
  | zero => simp [coeff_decode, bitCoeff]
  | succ i => simp [coeff_decode, bitCoeff, Nat.testBit_add_one, Polynomial.coeff_one]

theorem decode_injective : Function.Injective decode := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun p : BinaryPoly => p.coeff i) h
  change bitCoeff a i = bitCoeff b i at hh
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all [bitCoeff]

theorem decode_xor (a b : Nat) : decode (a ^^^ b) = decode a + decode b := by
  ext i
  rw [Polynomial.coeff_add]
  simp only [coeff_decode, bitCoeff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem decode_shiftLeft (a k : Nat) :
    decode (a <<< k) = decode a * X^k := by
  ext i
  rw [Polynomial.coeff_mul_X_pow', coeff_decode]
  by_cases h : k ≤ i <;> simp [coeff_decode, bitCoeff, Nat.testBit_shiftLeft, h]

theorem shift_add_one_eq_xor (n : Nat) (hn : n ≠ 0) :
    ((1 <<< n) + 1 : Nat) = (1 <<< n) ^^^ 1 := by
  have hpow : (1 : Nat) <<< n = 2^n := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hlt : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hy := Nat.two_pow_add_eq_or_of_lt hlt 1
  simp only [Nat.mul_one] at hy
  rw [hy]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = n
  · subst i
    have hf : (1 : Nat).testBit n = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact hn (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh)
    simp [hf]
  · simp [Ne.symm hi]

/-- For positive degree the two set bits of the modulus encode X^n − 1. -/
theorem decode_modulus (n : Nat) (hn : n ≠ 0) :
    decode ((1 <<< n) + 1) = (X^n - 1 : BinaryPoly) := by
  rw [shift_add_one_eq_xor n hn, decode_xor, decode_shiftLeft, decode_one]
  simp [sub_eq_add_neg, CharTwo.neg_eq]

private theorem dvd_step (p A B K : BinaryPoly) :
    (p ∣ A + B*K ∧ p ∣ B) ↔ (p ∣ A ∧ p ∣ B) := by
  constructor
  · rintro ⟨hab, hb⟩
    have ht := dvd_sub hab (dvd_mul_of_dvd_left hb K)
    exact ⟨by simpa using ht, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨dvd_add ha (dvd_mul_of_dvd_left hb K), hb⟩

/-- Characterization of each successful bounded Euclidean computation. -/
theorem cancel_spec (fuel a b g : Nat) (h : cancel fuel a b = some g)
    (p : BinaryPoly) : p ∣ decode g ↔ p ∣ decode a ∧ p ∣ decode b := by
  induction fuel generalizing a b with
  | zero => simp [cancel] at h
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      simp [cancel] at h
      subst g
      simp
    by_cases hb : b = 0
    · subst b
      simp [cancel, ha] at h
      subst g
      simp
    by_cases hle : b.log2 ≤ a.log2
    · simp [cancel, ha, hb, hle] at h
      rw [ih _ _ h, decode_xor, decode_shiftLeft, dvd_step]
    · simp [cancel, ha, hb, hle] at h
      rw [ih _ _ h, decode_xor, decode_shiftLeft, and_comm, dvd_step, and_comm]

theorem polynomialGcd_spec (a b g : Nat) (h : polynomialGcd a b = some g)
    (p : BinaryPoly) : p ∣ decode g ↔ p ∣ decode a ∧ p ∣ decode b :=
  cancel_spec _ _ _ _ h p

theorem isUnit_decode_iff (g : Nat) : IsUnit (decode g) ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp h
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hc' := h2 c hc.ne_zero
    apply decode_injective
    simpa [hc'] using he.symm
  · rintro rfl
    simp

/-- A returned binary integer equals one precisely when the decoded inputs
are coprime in the usual polynomial ring. -/
theorem polynomialGcd_one_iff (a b g : Nat) (h : polynomialGcd a b = some g) :
    g = 1 ↔ IsCoprime (decode a) (decode b) := by
  rw [← isUnit_decode_iff, ← EuclideanDomain.gcd_isUnit_iff]
  let D := EuclideanDomain.gcd (decode a) (decode b)
  have hgD : decode g ∣ D := by
    obtain ⟨ha, hb⟩ := (polynomialGcd_spec a b g h (decode g)).mp (dvd_refl _)
    exact EuclideanDomain.dvd_gcd ha hb
  have hDg : D ∣ decode g :=
    (polynomialGcd_spec a b g h D).mpr
      ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩
  exact ⟨fun hu => isUnit_of_dvd_unit hDg hu, fun hu => isUnit_of_dvd_unit hgD hu⟩

end EvenZ
