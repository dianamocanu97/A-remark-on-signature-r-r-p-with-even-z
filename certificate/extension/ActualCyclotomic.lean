import FromSignatures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
The concrete real trace field, the integral recurrence for its circular
generators, and their signature vectors under the numbered real embeddings.
-/

noncomputable section
namespace EvenFermat.Actual
open Polynomial
open scoped BigOperators

def angle (r a : ℕ) : ℝ := 2 * Real.pi * (a : ℝ) / (r : ℝ)

def trace (r : ℕ) : ℝ := 2 * Real.cos (angle r 1)

/-- The actual embedded maximal real cyclotomic field. -/
def RealCyclotomic (r : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({trace r} : Set ℝ)

def alpha (r : ℕ) : RealCyclotomic r :=
  ⟨trace r, IntermediateField.subset_adjoin ℚ {trace r} (Set.mem_singleton _)⟩

/-- Integral Chebyshev recurrence for (z^a-z^(-a))/(z-z^(-1)). -/
def U {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | a+2 => x * U x (a+1) - U x a

theorem map_U {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (a : ℕ) : f (U x a) = U (f x) a := by
  induction a using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more a ha hb => simp [U, ha, hb]

/-- Actual elements of F_r, given by a polynomial with integer coefficients. -/
def circularValue (r a : ℕ) : RealCyclotomic r := U (alpha r) a

/-- The recurrence proves the trigonometric formula, rather than assuming
    the signs of the units. No division or nonvanishing assumption is needed. -/
theorem U_sin (x : ℝ) (a : ℕ) :
    U (2 * Real.cos x) a * Real.sin x = Real.sin ((a : ℝ) * x) := by
  induction a using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more a ha hb =>
    have h₁ : ((a+2 : ℕ) : ℝ) * x = ((a+1 : ℕ) : ℝ) * x + x := by push_cast; ring
    have h₂ : (a : ℝ) * x = ((a+1 : ℕ) : ℝ) * x - x := by push_cast; ring
    have hrec : Real.sin (((a+2 : ℕ) : ℝ) * x) =
        2 * Real.cos x * Real.sin (((a+1 : ℕ) : ℝ) * x) - Real.sin ((a : ℝ) * x) := by
      rw [h₁, h₂, Real.sin_add, Real.sin_sub]
      ring
    rw [U, hrec, sub_mul, mul_assoc, ha, hb]

/-- Reduce the angle modulo r using the actual periodicity of sine. -/
theorem sin_angle_mod {r : ℕ} (hr : r ≠ 0) (a : ℕ) :
    Real.sin (angle r a) = Real.sin (angle r (a % r)) := by
  have hcast : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hnat : ((a % r : ℕ) : ℝ) + (r : ℝ) * ((a / r : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.mod_add_div a r
  have hangle : angle r a = angle r (a % r) + (a / r : ℕ) * (2 * Real.pi) := by
    unfold angle
    field_simp [hcast]
    linear_combination -2 * Real.pi * hnat
  rw [hangle, Real.sin_add_nat_mul_two_pi]

def negBit (x : ℝ) : F2 := if x < 0 then 1 else 0

theorem negBit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    negBit (x*y) = negBit x + negBit y := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [negBit, hx', hy', not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hx'.le hy'.le),
      CharTwo.add_self_eq_zero]
  · simp [negBit, hx', not_lt_of_ge hy'.le, mul_neg_of_neg_of_pos hx' hy']
  · simp [negBit, not_lt_of_ge hx'.le, hy', mul_neg_of_pos_of_neg hx' hy']
  · simp [negBit, not_lt_of_ge hx'.le, not_lt_of_ge hy'.le,
      not_lt_of_ge (mul_nonneg hx'.le hy'.le)]

/-- The threshold is the sign of the genuine real sine, not a stipulated bit. -/
theorem sin_threshold {r a : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (ha : a % r ≠ 0) :
    Real.sin (angle r a) ≠ 0 ∧
    negBit (Real.sin (angle r a)) = (if half r < a % r then 1 else 0) := by
  rw [sin_angle_mod (by omega : r ≠ 0) a]
  let v := a % r
  have hv : 0 < v := Nat.pos_of_ne_zero ha
  have hvr : v < r := Nat.mod_lt _ (by omega)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hvrR : (v : ℝ) < r := by exact_mod_cast hvr
  have hpos : 0 < angle r v := by
    unfold angle
    positivity
  have hup : angle r v < 2 * Real.pi := by
    unfold angle
    apply (div_lt_iff₀ hrR).2
    nlinarith [mul_lt_mul_of_pos_left hvrR (show 0 < 2*Real.pi by positivity)]
  change Real.sin (angle r v) ≠ 0 ∧ negBit (Real.sin (angle r v)) =
    (if half r < v then 1 else 0)
  by_cases h : half r < v
  · have h2 : r < 2*v := by unfold half at h; omega
    have h2R : (r : ℝ) < 2*(v : ℝ) := by exact_mod_cast h2
    have hlow : Real.pi < angle r v := by
      unfold angle
      apply (lt_div_iff₀ hrR).2
      nlinarith [mul_lt_mul_of_pos_left h2R Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := angle r v - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hs
    have hn : Real.sin (angle r v) < 0 := by linarith
    exact ⟨ne_of_lt hn, by simp [negBit, h, hn]⟩
  · have h2 : 2*v < r := by unfold half at h; omega
    have h2R : 2*(v : ℝ) < (r : ℝ) := by exact_mod_cast h2
    have hlow : angle r v < Real.pi := by
      unfold angle
      apply (div_lt_iff₀ hrR).2
      nlinarith [mul_lt_mul_of_pos_left h2R Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlow
    exact ⟨ne_of_gt hs, by simp [negBit, h, not_lt_of_ge hs.le]⟩

/-- Nonzero residues of powers of 2. -/
theorem twoResidue_ne_zero {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (j : ℕ) :
    2^j % r ≠ 0 := by
  have hz : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    have htwo : (2 : ZMod r).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (n := r) (a := 2) (by omega))
    rw [htwo, ZMod.val_zero] at hv
    omega
  intro h
  apply pow_ne_zero j hz
  apply (ZMod.val_eq_zero _).mp
  rw [← ZMod.val_natCast r (2^j)] at h
  push_cast at h
  exact h

/-- The cyclic numbering of real embeddings, constructed in RealEmbeddings. -/
structure EmbeddingEnumeration (r : ℕ) where
  embeddings : Fin (half r) ≃ (RealCyclotomic r →+* ℝ)
  onTrace : ∀ j, embeddings j (alpha r) = 2 * Real.cos (angle r (2^j.val))

/-- The coordinate vector uses real embeddings of the concrete field. -/
def signature (r : ℕ) (e : EmbeddingEnumeration r) (a : ℕ) : Fin (half r) → F2 :=
  fun j => negBit (e.embeddings j (circularValue r a))

def prefixVector (n : ℕ) (t : ℕ → F2) (k : ℕ) : Fin n → F2 :=
  fun j => t (j.val+k) + t j.val

def edgeVector (n : ℕ) (t : ℕ → F2) (k : ℕ) : Fin n → F2 :=
  fun j => t (j.val+k+1) + t (j.val+k)

/-- Sign of each actual field element u_(2^k) at every real embedding. -/
theorem signature_power {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (e : EmbeddingEnumeration r) (k : ℕ) :
    signature r e (2^k) = prefixVector (half r) (threshold r) k := by
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  funext j
  let b := e.embeddings j (circularValue r (2^k))
  have hU : b = U (2 * Real.cos (angle r (2^j.val))) (2^k) := by
    dsimp [b, circularValue]
    rw [map_U, e.onTrace]
  have hangle : ((2^k : ℕ) : ℝ) * angle r (2^j.val) = angle r (2^(j.val+k)) := by
    rw [angle, angle, pow_add, Nat.cast_mul]
    ring
  have hm : b * Real.sin (angle r (2^j.val)) = Real.sin (angle r (2^(j.val+k))) := by
    rw [hU, U_sin, hangle]
  have hj := sin_threshold hr ho (twoResidue_ne_zero hr j.val)
  have hk := sin_threshold hr ho (twoResidue_ne_zero hr (j.val+k))
  have hb : b ≠ 0 := by
    intro h; rw [h, zero_mul] at hm; exact hk.1 hm.symm
  have hs := congrArg negBit hm
  rw [negBit_mul hb hj.1, hj.2, hk.2] at hs
  change negBit b = threshold r (j.val+k) + threshold r j.val
  change negBit b + threshold r j.val = threshold r (j.val+k) at hs
  calc
    negBit b = (negBit b + threshold r j.val) + threshold r j.val := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by rw [hs]

/-- Direct generator-span comparison: differences of consecutive prefixes
    give the individual edges. Works over F2 for any sequence. -/
theorem prefix_span_eq_edges (n : ℕ) (t : ℕ → F2) :
    Submodule.span F2 (Set.range (fun k : Fin (n+1) => prefixVector n t k.val)) =
    Submodule.span F2 (Set.range (fun k : Fin n => edgeVector n t k.val)) := by
  let P := Submodule.span F2 (Set.range (fun k : Fin (n+1) => prefixVector n t k.val))
  let E := Submodule.span F2 (Set.range (fun k : Fin n => edgeVector n t k.val))
  have step (k : ℕ) : prefixVector n t (k+1) = prefixVector n t k + edgeVector n t k := by
    funext j
    change t (j.val+(k+1)) + t j.val =
      (t (j.val+k) + t j.val) + (t (j.val+k+1) + t (j.val+k))
    rw [← Nat.add_assoc]
    calc
      _ = (t (j.val+k+1) + t j.val) + (t (j.val+k) + t (j.val+k)) := by
        rw [CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by ac_rfl
  have pref (k : ℕ) : k ≤ n → prefixVector n t k ∈ E := by
    induction k with
    | zero =>
      intro _
      have hzero : prefixVector n t 0 = 0 := by
        funext j; simp [prefixVector, CharTwo.add_self_eq_zero]
      rw [hzero]; exact E.zero_mem
    | succ k ih =>
      intro hk
      rw [step]
      exact E.add_mem (ih (by omega)) (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact pref k.val (by omega : k.val ≤ n)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hp : prefixVector n t k.val ∈ P := Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩
    have hq : prefixVector n t (k.val+1) ∈ P := Submodule.subset_span ⟨⟨k.val+1, by omega⟩, rfl⟩
    have he : edgeVector n t k.val = prefixVector n t (k.val+1) + prefixVector n t k.val := by
      rw [step]
      funext j
      change edgeVector n t k.val j =
        (prefixVector n t k.val j + edgeVector n t k.val j) + prefixVector n t k.val j
      rw [add_comm (prefixVector n t k.val j) (edgeVector n t k.val j),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    change edgeVector n t k.val ∈ P
    rw [he]
    exact P.add_mem hq hp

/-- Span of the signatures of the generators indexed by powers of 2. -/
def actualSignatureSpan (r : ℕ) (e : EmbeddingEnumeration r) :
    Submodule F2 (Fin (half r) → F2) :=
  Submodule.span F2 (Set.range (fun k : Fin (half r+1) => signature r e (2^k.val)))

theorem actual_span_eq_edges {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (e : EmbeddingEnumeration r) :
    actualSignatureSpan r e =
      Submodule.span F2 (Set.range (fun k : Fin (half r) => edgeVector (half r) (threshold r) k.val)) := by
  unfold actualSignatureSpan
  simp_rw [signature_power hr e]
  exact prefix_span_eq_edges _ _

end EvenFermat.Actual

#print axioms EvenFermat.Actual.U_sin
#print axioms EvenFermat.Actual.sin_threshold
#print axioms EvenFermat.Actual.signature_power
#print axioms EvenFermat.Actual.actual_span_eq_edges
