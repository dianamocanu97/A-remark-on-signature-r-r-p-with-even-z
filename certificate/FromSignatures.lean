import Arithmetic
import Polynomial

/-!
# From circular-unit signature rank to the asymptotic Diophantine statement

The number-field and Diophantine inputs are explicit hypotheses. Polynomial
rank, cyclic span, and the finite-arithmetic equivalence come from checked lemmas.
-/

noncomputable section

namespace EvenFermat

open Polynomial
open scoped BigOperators

/-- Abstract group calculation used when the generators of C are signed
prefix products of the conjugates of one circular unit. The hypotheses specify
the generator presentation, Galois stability, and the two cyclotomic identities. -/
theorem conjugatePrefixes_generate {G ι : Type*} [CommGroup G]
    (C : Subgroup G) (n : ℕ) (c : ℕ → G) (sign : G) (u : ι → G)
    (presentation : C = Subgroup.closure (insert sign (Set.range u)))
    (conjugates_mem : ∀ j < n, c j ∈ C)
    (sign_prod : ∏ j ∈ Finset.range n, c j = sign)
    (representatives : ∀ a, ∃ k ≤ n,
        u a = ∏ j ∈ Finset.range k, c j ∨ u a = sign * ∏ j ∈ Finset.range k, c j) :
    C = Subgroup.closure (Set.range (fun j : Fin n => c j)) := by
  let D := Subgroup.closure (Set.range (fun j : Fin n => c j))
  have prefixes (k : ℕ) (hk : k ≤ n) : ∏ j ∈ Finset.range k, c j ∈ D := by
    apply D.prod_mem
    intro j hj
    exact Subgroup.subset_closure ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩, rfl⟩
  have hsign : sign ∈ D := sign_prod ▸ prefixes n (le_refl _)
  apply le_antisymm
  · rw [presentation]
    apply (Subgroup.closure_le D).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨a, rfl⟩
    · exact hsign
    · obtain ⟨k, hk, h | h⟩ := representatives a
      · rw [h]; exact prefixes k hk
      · rw [h]; exact D.mul_mem hsign (prefixes k hk)
  · apply (Subgroup.closure_le C).mpr
    rintro _ ⟨j, rfl⟩
    exact conjugates_mem j j.isLt

/-- Rank of multiplication by the manuscript's S on F₂[X]/(X^n-1). -/
def quotientSignatureRank (r : ℕ) : ℕ :=
  Module.finrank F2 (LinearMap.range
    (LinearMap.mulLeft F2 (AdjoinRoot.mk ((X : BinPoly)^half r - 1) (signaturePolynomial r))))

/-- Full rank for the actual multiplication operator is equivalent to the stated gcd test. -/
theorem quotientSignatureRank_full {r : ℕ} (hr : 5 ≤ r) :
    quotientSignatureRank r = half r ↔ gcdTest r := by
  let H : BinPoly := X ^ half r - 1
  let S := signaturePolynomial r
  have hn : half r ≠ 0 := by unfold half; omega
  have hm : H.Monic := by simpa only [map_one] using (monic_X_pow_sub_C (1 : F2) hn)
  have hd : H.natDegree = half r := by
    simpa only [map_one] using (natDegree_X_pow_sub_C (R := F2) (n := half r) (r := 1))
  let m := LinearMap.mulLeft F2 (AdjoinRoot.mk H S)
  letI : Module.Finite F2 (AdjoinRoot H) := hm.finite_adjoinRoot
  have dim : Module.finrank F2 (AdjoinRoot H) = half r := (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans hd
  change Module.finrank F2 (LinearMap.range m) = half r ↔ IsCoprime S H
  rw [← FermatAudit.quotient_mul_bijective_iff]
  change Module.finrank F2 (LinearMap.range m) = half r ↔ Function.Bijective m
  constructor
  · intro h
    have full := Submodule.eq_top_of_finrank_eq (h.trans dim.symm)
    have onto := LinearMap.range_eq_top.mp full
    exact ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩
  · intro h
    rw [LinearMap.range_eq_top.mpr h.2, finrank_top, dim]

/-- The quotient operator rank is exactly the dimension of the span of shifts of S. -/
theorem signatureRank_shift_span {r : ℕ} (hr : 5 ≤ r) :
    let H : BinPoly := X ^ half r - 1
    quotientSignatureRank r =
      Module.finrank F2 (Submodule.span F2
        (Set.range (fun j : Fin H.natDegree =>
          AdjoinRoot.mk H (signaturePolynomial r * X ^ (j : ℕ))))) := by
  intro H
  have hn : half r ≠ 0 := by unfold half; omega
  have hm : H.Monic := by simpa only [map_one] using (monic_X_pow_sub_C (1 : F2) hn)
  unfold quotientSignatureRank
  rw [FermatAudit.quotient_mul_range_is_shift_span (signaturePolynomial r) H hm.ne_zero]

/-- External arithmetic inputs for the narrow class parity lemma are specified separately. -/
theorem parityFromSignatures {r : ℕ} (hr : 5 ≤ r) (hNarrow sigRank : ℕ)
    (dummit : (¬ 2 ∣ hNarrow) ↔ sigRank = half r)
    (signatures : primitiveTwo r → sigRank = quotientSignatureRank r)
    (hp : primitiveTwo r) : (¬ 2 ∣ hNarrow) ↔ gcdTest r := by
  rw [dummit, signatures hp, quotientSignatureRank_full hr]

/-- Conditional Theorem 1.4 with separate Frobenius, class, circular-signature,
and Diophantine inputs. Its conclusion quantifies over integer solutions. -/
theorem fromSignatures {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (inert : Prop) (hNarrow sigRank : ℕ)
    (frobenius : inert ↔ signedOrder r (half r))
    (dummit : (¬ 2 ∣ hNarrow) ↔ sigRank = half r)
    (signatures : primitiveTwo r → sigRank = quotientSignatureRank r)
    (mocanu : permitted r → inert → (¬ 2 ∣ hNarrow) → asymptotic r)
    (hc : permitted r) (hp : primitiveTwo r) (hg : gcdTest r) : asymptotic r :=
  theorem14_conditional hr inert hNarrow frobenius
    (parityFromSignatures hr hNarrow sigRank dummit signatures) mocanu hc hp hg

end EvenFermat

#print axioms EvenFermat.conjugatePrefixes_generate
#print axioms EvenFermat.quotientSignatureRank_full
#print axioms EvenFermat.signatureRank_shift_span
#print axioms EvenFermat.parityFromSignatures
#print axioms EvenFermat.fromSignatures
