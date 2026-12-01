import EnumerationMathlib
import Packing
import FromSignatures

/-! Entry points for the paper. The explicit finite set consists of the entries
in the checked companion file. The arithmetic and polynomial characterization
is unconditional. Only the final Diophantine inference takes external inputs. -/

namespace EvenFermat
open EvenZ Polynomial

def conductors : Finset ℕ := (published.getD []).toFinset

theorem published_eq_scan : published = some (scan 100000).accepted :=
  census_facts.2.2.2.2.2.2.2.symm

private theorem list_set_transport {a : Option (List ℕ)} {l : List ℕ} (h : a = some l) :
    (a.getD []).toFinset = l.toFinset := by rw [h]; rfl

theorem conductors_eq_scan : conductors = (scan 100000).accepted.toFinset :=
  list_set_transport published_eq_scan

theorem conductors_card : conductors.card = 3160 :=
  (congrArg Finset.card conductors_eq_scan).trans accepted_card

theorem mem_conductors_iff (r : ℕ) : r ∈ conductors ↔
    5 ≤ r ∧ r ≤ 100000 ∧ r.Prime ∧ permitted r ∧ primitiveTwo r ∧ gcdTest r := by
  calc
    r ∈ conductors ↔ r ∈ (scan 100000).accepted.toFinset := Iff.of_eq (congrArg (fun U : Finset ℕ => r ∈ U) conductors_eq_scan)
    _ ↔ r ∈ (scan 100000).accepted := List.mem_toFinset
    _ ↔ _ := (mem_scan 100000 r).trans ?_
  constructor
  · rintro ⟨lo, hi, pp, hc, ort, g⟩
    exact ⟨lo, hi, (primeTest_iff_prime r).mp pp, hc,
      (primitiveTwoTest_iff_orderOf r (by omega)).mp ort, (testGcd_correct lo g).mp rfl⟩
  · rintro ⟨lo, hi, pp, hc, hp, hg⟩
    have pt := (primeTest_iff_prime r).mpr pp
    have ot := (primitiveTwoTest_iff_orderOf r (by omega)).mpr hp
    obtain ⟨g,h⟩ := testGcd_defined r lo hi pt hc ot
    have eg := (testGcd_correct lo h).mpr hg
    exact ⟨lo, hi, pt, hc, ot, eg ▸ h⟩

/-- The same gcd as in Davis's original convention, at the actual signature data. -/
theorem davis_gcd_actual {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hp : primitiveTwo r) :
    EuclideanDomain.gcd (signaturePolynomial r) (X^half r - 1) =
      EuclideanDomain.gcd (1 + (1+X)*halfPoly (threshold r) (half r)) (X^half r - 1) :=
  FermatAudit.davis_gcd_eq _ _ _ (by unfold half; omega)
    (davisSignature hr (primitiveTwo_permitted hr hp))

/-- A member of the published list has the paper's Diophantine property once
the indicated arithmetic theorems for its cyclotomic field are supplied. -/
theorem corollary15_conditional {r : ℕ} (hmem : r ∈ conductors)
    (inert : Prop) (hNarrow sigRank : ℕ)
    (frobenius : inert ↔ signedOrder r (half r))
    (dummit : (¬ 2 ∣ hNarrow) ↔ sigRank = half r)
    (signatures : primitiveTwo r → sigRank = quotientSignatureRank r)
    (mocanu : permitted r → inert → (¬ 2 ∣ hNarrow) → asymptotic r) : asymptotic r := by
  obtain ⟨lo, _, pp, hc, hp, hg⟩ := (mem_conductors_iff r).mp hmem
  letI : Fact r.Prime := ⟨pp⟩
  exact fromSignatures lo inert hNarrow sigRank frobenius dummit signatures mocanu hc hp hg

end EvenFermat

#print axioms EvenFermat.conductors_card
#print axioms EvenFermat.mem_conductors_iff
#print axioms EvenFermat.davis_gcd_actual
#print axioms EvenFermat.signature_at_one
#print axioms EvenFermat.signedOrder_primitive
#print axioms EvenFermat.primitiveTwo_permitted
#print axioms EvenFermat.hypotheses_iff
#print axioms EvenZ.decode_signature
#print axioms EvenZ.testGcd_correct
#print axioms EvenFermat.corollary15_conditional
