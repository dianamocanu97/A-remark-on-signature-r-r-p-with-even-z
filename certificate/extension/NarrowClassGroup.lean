import CircularUnits
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The narrow ideal class group and the precise external parity input. -/

noncomputable section
namespace EvenFermat.Actual
open scoped NumberField nonZeroDivisors

/-- Nonzero field elements positive in every real embedding. -/
def totallyPositiveUnits (K : Type*) [Field K] : Subgroup Kˣ :=
  (fieldSignatureHom (id : (K →+* ℝ) → (K →+* ℝ))).ker

theorem mem_totallyPositiveUnits_iff {K : Type*} [Field K] (u : Kˣ) :
    u ∈ totallyPositiveUnits K ↔ ∀ f : K →+* ℝ, 0 < f (u : K) := by
  change (fun f : K →+* ℝ => negBit (f (u : K))) = (0 : (K →+* ℝ) → F2) ↔ _
  rw [funext_iff]
  constructor
  · intro h f
    by_contra! hn
    have hneg := lt_of_le_of_ne hn ((map_ne_zero f).mpr u.ne_zero)
    simpa [negBit, hneg] using h f
  · intro h f
    exact if_neg (not_lt_of_ge (h f).le)

/-- Principal fractional ideals with a totally positive generator. -/
def positivePrincipalIdeals (K : Type*) [Field K] [NumberField K] :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (totallyPositiveUnits K).map (toPrincipalIdeal (𝓞 K) K)

/-- The group of invertible fractional ideals modulo the totally positive principal ideals. -/
abbrev NarrowClassGroup (K : Type*) [Field K] [NumberField K] :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ positivePrincipalIdeals K

/-- The narrow class group of a number field is finite. -/
instance narrowClassGroup_finite (K : Type*) [Field K] [NumberField K] :
    Finite (NarrowClassGroup K) := by
  let P := totallyPositiveUnits K
  let f := toPrincipalIdeal (𝓞 K) K
  haveI : P.FiniteIndex := by
    change (fieldSignatureHom (id : (K →+* ℝ) → (K →+* ℝ))).ker.FiniteIndex
    infer_instance
  letI : (P ⊔ f.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  haveI : Finite ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ f.range) :=
    Finite.of_equiv (ClassGroup (𝓞 K)) (ClassGroup.equiv (R := 𝓞 K) (K := K)).toEquiv
  letI : f.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (P.map f).FiniteIndex := by
    constructor
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  change Finite ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ P.map f)
  infer_instance

def narrowClassNumber (K : Type*) [Field K] [NumberField K] : ℕ := Nat.card (NarrowClassGroup K)

theorem narrowClassNumber_pos (K : Type*) [Field K] [NumberField K] :
    0 < narrowClassNumber K := Nat.card_pos

/-- Full circular unit signatures, intrinsically indexed by all real embeddings. -/
def circularSignaturesFull {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) : Prop :=
  ∀ v : (RealCyclotomic r →+* ℝ) → F2, ∃ u ∈ circularUnits hr,
    ∀ f, negBit (f ((u : 𝓞 (RealCyclotomic r)) : RealCyclotomic r)) = v f

theorem circularSignaturesFull_iff {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (e : EmbeddingEnumeration r) :
    circularSignaturesFull hr ↔ circularSignatureImage hr e = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro v _
    obtain ⟨u, hu, hs⟩ := h (fun f => v (e.embeddings.symm f))
    refine ⟨u, hu, ?_⟩
    funext j
    change negBit (e.embeddings j ((u : 𝓞 (RealCyclotomic r)) : RealCyclotomic r)) = v j
    simpa only [Equiv.symm_apply_apply] using hs (e.embeddings j)
  · intro h v
    have hv : (fun j => v (e.embeddings j)) ∈ circularSignatureImage hr e := by rw [h]; trivial
    obtain ⟨u, hu, hs⟩ := hv
    refine ⟨u, hu, fun f => ?_⟩
    have he := congrFun hs (e.embeddings.symm f)
    change negBit (e.embeddings (e.embeddings.symm f)
      ((u : 𝓞 (RealCyclotomic r)) : RealCyclotomic r)) = v (e.embeddings (e.embeddings.symm f)) at he
    simpa only [Equiv.apply_symm_apply] using he

/-- Dummit, Proposition 1 (4) iff (6), for the prime conductor real field. -/
def DummitParity {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) : Prop :=
  (¬ 2 ∣ narrowClassNumber (RealCyclotomic r)) ↔ circularSignaturesFull hr

/-- Lemma 2.1 of the manuscript, with Dummit's published parity theorem as input. -/
theorem lemma21 {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hp : primitiveTwo r)
    (dummit : DummitParity hr) : (¬ 2 ∣ narrowClassNumber (RealCyclotomic r)) ↔ gcdTest r := by
  let e := embeddingEnumeration hr hp
  calc
    (¬ 2 ∣ narrowClassNumber (RealCyclotomic r)) ↔ circularSignaturesFull hr := dummit
    _ ↔ circularSignatureImage hr e = ⊤ := circularSignaturesFull_iff hr e
    _ ↔ gcdTest r := by
      rw [circularSignatureImage_eq_standard hr hp, standard_span_eq_power_span hr hp]
      exact actual_full_iff_gcd hr hp e

end EvenFermat.Actual

#print axioms EvenFermat.Actual.mem_totallyPositiveUnits_iff
#print axioms EvenFermat.Actual.narrowClassGroup_finite
#print axioms EvenFermat.Actual.lemma21
