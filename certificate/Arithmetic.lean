import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Algebraic and arithmetic parts of the certificate. All theorems in this file
are proved by Lean's kernel without native evaluation. -/

namespace EvenFermat
open Polynomial
open scoped BigOperators

abbrev F2 := ZMod 2
abbrev BinPoly := Polynomial F2

def half (r : ℕ) := (r - 1) / 2

def permitted (r : ℕ) : Prop := r % 8 = 3 ∨ r % 8 = 5

noncomputable def threshold (r j : ℕ) : F2 :=
  if half r < (2 ^ j) % r then 1 else 0

noncomputable def halfPoly (t : ℕ → F2) (n : ℕ) : BinPoly :=
  ∑ j ∈ Finset.range n, C (t j) * X ^ j

noncomputable def edgePoly (t : ℕ → F2) (n : ℕ) : BinPoly :=
  ∑ j ∈ Finset.range n, C (t (j+1) + t j) * X ^ j

noncomputable def signaturePolynomial (r : ℕ) : BinPoly :=
  edgePoly (threshold r) (half r)

-- Telescoping including BOTH endpoints. This identity also holds when n is even.
theorem telescoping (t : ℕ → F2) (n : ℕ) :
    X * edgePoly t n =
    (1 + X) * halfPoly t n + C (t 0) + C (t n) * X ^ n := by
  induction n with
  | zero => simp [edgePoly, halfPoly, CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [show edgePoly t (n+1) = edgePoly t n + C (t (n+1) + t n) * X ^ n by
          simp [edgePoly, Finset.sum_range_succ],
        show halfPoly t (n+1) = halfPoly t n + C (t n) * X ^ n by
          simp [halfPoly, Finset.sum_range_succ]]
    rw [mul_add, ih, map_add, pow_succ]
    ring

theorem davisIdentity (t : ℕ → F2) (n : ℕ) (h0 : t 0 = 0) (hn : t n = 1) :
    X * edgePoly t n = (1 + X) * halfPoly t n + X ^ n := by
  simpa [h0, hn] using telescoping t n

-- This definition uses the actual residue field, not a supplied order predicate.
def primitiveTwo (r : ℕ) : Prop := orderOf (2 : ZMod r) = r - 1

-- Characterization of the order in the quotient by {1,-1} via all powers.
def signedOrder (r f : ℕ) : Prop :=
  ∀ k : ℕ, f ∣ k ↔ (2 : ZMod r)^k = 1 ∨ (2 : ZMod r)^k = -1

theorem signedOrder_iff {r f : ℕ} [Fact r.Prime] :
    signedOrder r f ↔ f = orderOf ((2 : ZMod r)^2) := by
  have period (k : ℕ) : orderOf ((2 : ZMod r)^2) ∣ k ↔
      (2 : ZMod r)^k = 1 ∨ (2 : ZMod r)^k = -1 := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_right_comm, sq_eq_one_iff]
  constructor
  · intro h
    exact Nat.dvd_antisymm (((h _).2 ((period _).1 (dvd_refl _))))
      ((period _).2 ((h _).1 (dvd_refl _)))
  · rintro rfl
    exact period

theorem eulerTwo {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) :
    (2 : ZMod r) ^ half r = -1 := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  have hn : (r - 1) / 2 = r / 2 := by omega
  have hsymbol : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hc with h | h <;> simp [hodd, h]
  have h := legendreSym.eq_pow r 2
  rw [hsymbol] at h
  simpa [half, hn] using h.symm

theorem threshold_endpoints {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) :
    threshold r 0 = 0 ∧ threshold r (half r) = 1 := by
  have hfirst : ¬ half r < 1 := by unfold half; omega
  have hpow : ((2 ^ half r : ℕ) : ZMod r) = -1 := by
    simpa using eulerTwo hr hc
  have hres := congrArg ZMod.val hpow
  rw [ZMod.val_natCast] at hres
  have hneg : (-1 : ZMod r).val = r-1 := by
    cases r with
    | zero => omega
    | succ r => exact ZMod.val_neg_one r
  rw [hneg] at hres
  have hlast : half r < r - 1 := by unfold half; omega
  simp [threshold, Nat.mod_eq_of_lt (show 1 < r by omega), hfirst, hres, hlast]

theorem davisSignature {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) :
    X * signaturePolynomial r = (1 + X) * halfPoly (threshold r) (half r) + X ^ half r :=
  davisIdentity _ _ (threshold_endpoints hr hc).1 (threshold_endpoints hr hc).2

theorem signature_at_one {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) :
    (signaturePolynomial r).eval 1 = 1 := by
  have h := congrArg (Polynomial.eval (1 : F2)) (davisSignature hr hc)
  simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    CharTwo.add_self_eq_zero] using h

theorem primitiveTwo_permitted {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) : permitted r := by
  by_contra hc
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  have hcls : r % 8 = 1 ∨ r % 8 = 7 := by unfold permitted at hc; omega
  have hpos : 0 < r / 2 := by omega
  have hs : legendreSym r 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hodd, hcls]
  have h := legendreSym.eq_pow r 2
  rw [hs] at h
  have hpow : (2 : ZMod r) ^ (r/2) = 1 := by simpa using h.symm
  have hle := orderOf_le_of_pow_eq_one hpos hpow
  unfold primitiveTwo at hp
  omega

theorem doubleDividesOrder {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) :
    2 ∣ orderOf (2 : ZMod r) := by
  have h := orderOf_pow_dvd (x := (2 : ZMod r)) (half r)
  rw [eulerTwo hr hc, orderOf_neg_one, ringChar.eq (ZMod r) r, if_neg (by omega)] at h
  exact h

theorem signedOrder_primitive {r : ℕ} [Fact r.Prime]
    (hr : 5 ≤ r) (hc : permitted r) :
    signedOrder r (half r) ↔ primitiveTwo r := by
  rw [signedOrder_iff, orderOf_pow_of_dvd (by decide : 2 ≠ 0) (doubleDividesOrder hr hc)]
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  have hd := doubleDividesOrder hr hc
  unfold primitiveTwo half
  omega

/-- The conclusion is a concrete sentence about integer solutions. -/
def asymptotic (r : ℕ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x y z : ℤ,
    x ≠ 0 → y ≠ 0 → z ≠ 0 → Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    (2 : ℤ) ∣ z → x^r + y^r ≠ z^p

noncomputable def gcdTest (r : ℕ) : Prop :=
  IsCoprime (signaturePolynomial r) ((X : BinPoly)^half r - 1)

theorem hypotheses_iff {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (inert : Prop) (hNarrow : ℕ)
    (frobenius : inert ↔ signedOrder r (half r))
    (parity : primitiveTwo r → (¬ 2 ∣ hNarrow ↔ gcdTest r)) :
    (permitted r ∧ inert ∧ ¬ 2 ∣ hNarrow) ↔
      (permitted r ∧ primitiveTwo r ∧ gcdTest r) := by
  constructor
  · rintro ⟨hc, hi, hn⟩
    have hp := (signedOrder_primitive hr hc).mp (frobenius.mp hi)
    exact ⟨hc, hp, (parity hp).mp hn⟩
  · rintro ⟨hc, hp, hg⟩
    exact ⟨hc, frobenius.mpr ((signedOrder_primitive hr hc).mpr hp), (parity hp).mpr hg⟩

/-- The three unformalized number-field interfaces are explicit local hypotheses.
In the application 'inert' refers to the unique dyadic prime of the maximal real
cyclotomic subfield and 'hNarrow' is its narrow class number. -/
theorem theorem14_conditional {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (inert : Prop) (hNarrow : ℕ)
    (frobenius : inert ↔ signedOrder r (half r))
    (parity : primitiveTwo r → (¬ 2 ∣ hNarrow ↔ gcdTest r))
    (mocanu : permitted r → inert → (¬ 2 ∣ hNarrow) → asymptotic r)
    (hc : permitted r) (hp : primitiveTwo r) (hg : gcdTest r) : asymptotic r :=
  mocanu hc (frobenius.mpr ((signedOrder_primitive hr hc).mpr hp)) ((parity hp).mpr hg)

end EvenFermat
