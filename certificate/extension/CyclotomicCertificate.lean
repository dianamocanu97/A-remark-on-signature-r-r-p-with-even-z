import Certificate
import NarrowClassGroup
import Inertness

/-! The manuscript's main criterion and its specialization to the certified list. -/

noncomputable section
namespace EvenFermat.Actual

/-- Corrected Corollary 7 of Mocanu (arXiv:2212.10627v2), as an external input. -/
def MocanuCriterion (r : ℕ) [Fact r.Prime] : Prop :=
  5 ≤ r → permitted r → TwoInert r →
    (¬ 2 ∣ narrowClassNumber (RealCyclotomic r)) → asymptotic r

/-- The hypotheses of the two manuscript criteria are equivalent. -/
theorem hypotheses_iff {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (dummit : DummitParity hr) :
    (permitted r ∧ TwoInert r ∧ ¬ 2 ∣ narrowClassNumber (RealCyclotomic r)) ↔
      (permitted r ∧ primitiveTwo r ∧ gcdTest r) := by
  constructor
  · rintro ⟨hc, hi, hn⟩
    have hp := (twoInert_iff_primitiveTwo hr hc).mp hi
    exact ⟨hc, hp, (lemma21 hr hp dummit).mp hn⟩
  · rintro ⟨hc, hp, hg⟩
    exact ⟨hc, twoInert_of_primitiveTwo hr hp, (lemma21 hr hp dummit).mpr hg⟩

/-- Theorem 1.4. The only external inputs are Dummit's parity theorem and
    Mocanu's criterion on the concrete cyclotomic field. -/
theorem theorem14 {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hc : permitted r) (hp : primitiveTwo r) (hg : gcdTest r)
    (dummit : DummitParity hr) (mocanu : MocanuCriterion r) : asymptotic r :=
  mocanu hr hc (twoInert_of_primitiveTwo hr hp) ((lemma21 hr hp dummit).mpr hg)

/-- Both assertions in Corollary 1.5 for the published conductor list. -/
theorem corollary15
    (dummit : ∀ (r : ℕ) [Fact r.Prime] (hr : 5 ≤ r), DummitParity hr)
    (mocanu : ∀ (r : ℕ) [Fact r.Prime], MocanuCriterion r) :
    conductors.card = 3160 ∧ ∀ r ∈ conductors, asymptotic r := by
  refine ⟨conductors_card, ?_⟩
  intro r hmem
  obtain ⟨hr, _, hprime, hc, hp, hg⟩ := (mem_conductors_iff r).mp hmem
  letI : Fact r.Prime := ⟨hprime⟩
  exact theorem14 hr hc hp hg (dummit r hr) (mocanu r)

end EvenFermat.Actual

#print axioms EvenFermat.Actual.hypotheses_iff
#print axioms EvenFermat.Actual.theorem14
#print axioms EvenFermat.Actual.corollary15
