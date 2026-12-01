import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Rank and invertibility of multiplication in a polynomial quotient

The proofs apply in arbitrary characteristic, including when the modulus has
repeated roots. The final results specialize the modulus to X^n - 1 over F₂.
-/

noncomputable section

open Polynomial

namespace FermatAudit

/-- Multiplication in R[X]/(H) is bijective exactly when S and H satisfy Bézout. -/
theorem quotient_mul_bijective_iff {R : Type*} [CommRing R] (S H : R[X]) :
    Function.Bijective (fun x : AdjoinRoot H => AdjoinRoot.mk H S * x) ↔
      IsCoprime S H := by
  rw [← IsUnit.isUnit_iff_mulLeft_bijective, isUnit_iff_exists_inv']
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective u
    have hd : H ∣ 1 - v * S := AdjoinRoot.mk_eq_zero.mp (by
      rw [map_sub, map_one, map_mul, hu, sub_self])
    obtain ⟨w, hw⟩ := hd
    refine ⟨v, w, ?_⟩
    rw [mul_comm w H, ← hw, add_sub_cancel]
  · rintro ⟨v, w, h⟩
    refine ⟨AdjoinRoot.mk H v, ?_⟩
    simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one]
      using congrArg (AdjoinRoot.mk H) h

/-- For each divisor of the cyclic modulus, both conventions give the same
divisibility test. This retains the multiplicity of every irreducible factor. -/
theorem davis_common_factors {R : Type*} [CommRing R] (S T D : R[X]) (n : ℕ)
    (hn : n ≠ 0) (hid : X * S = (1 + X) * T + X ^ n) (hd : D ∣ X ^ n - 1) :
    D ∣ S ↔ D ∣ 1 + (1 + X) * T := by
  let φ := AdjoinRoot.mk D
  have hpow : φ X ^ n = 1 := by
    have hz : φ (X ^ n - 1) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at hz
  have hX : IsUnit (φ X) := (isUnit_pow_iff hn).mp (by rw [hpow]; exact isUnit_one)
  have hEq : φ X * φ S = φ (1 + (1 + X) * T) := by
    rw [← map_mul, hid, map_add, map_pow, hpow, add_comm, map_add, map_one]
  change D ∣ S ↔ D ∣ 1 + (1 + X) * T
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero]
  change φ S = 0 ↔ φ (1 + (1 + X) * T) = 0
  rw [← hEq]
  exact ⟨fun h => by rw [h, mul_zero],
    fun h => hX.mul_left_cancel (h.trans (mul_zero _).symm)⟩

private theorem binary_monic {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  have one_of_nonzero : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact one_of_nonzero _ (leadingCoeff_ne_zero.mpr hp)

/-- Equality of the actual binary Euclidean gcds in the two conventions. -/
theorem davis_gcd_eq (S T : (ZMod 2)[X]) (n : ℕ) (hn : n ≠ 0)
    (hid : X * S = (1 + X) * T + X ^ n) :
    EuclideanDomain.gcd S (X ^ n - 1) =
      EuclideanDomain.gcd (1 + (1 + X) * T) (X ^ n - 1) := by
  let H : (ZMod 2)[X] := X ^ n - 1
  have hm : H.Monic := by simpa only [map_one] using (monic_X_pow_sub_C (1 : ZMod 2) hn)
  have mg (p : (ZMod 2)[X]) : (EuclideanDomain.gcd p H).Monic :=
    binary_monic fun h => hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  apply eq_of_monic_of_associated (mg _) (mg _)
  apply associated_of_dvd_dvd
  · have dh := EuclideanDomain.gcd_dvd_right S H
    exact EuclideanDomain.dvd_gcd
      ((davis_common_factors S T _ n hn hid dh).mp (EuclideanDomain.gcd_dvd_left S H)) dh
  · have dh := EuclideanDomain.gcd_dvd_right (1 + (1 + X) * T) H
    exact EuclideanDomain.dvd_gcd
      ((davis_common_factors S T _ n hn hid dh).mpr (EuclideanDomain.gcd_dvd_left _ H)) dh

/-- The image is spanned by the monomial shifts of S, with exponents below deg H. -/
theorem quotient_mul_range_is_shift_span {K : Type*} [Field K]
    (S H : K[X]) (hH : H ≠ 0) :
    LinearMap.range (LinearMap.mulLeft K (AdjoinRoot.mk H S)) =
      Submodule.span K (Set.range (fun i : Fin H.natDegree =>
        AdjoinRoot.mk H (S * X ^ (i : ℕ)))) := by
  rw [LinearMap.range_eq_map, ← (AdjoinRoot.powerBasis hH).basis.span_eq,
    Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span K)
  apply congrArg Set.range
  funext i
  simp only [Function.comp_apply, LinearMap.mulLeft_apply,
    (AdjoinRoot.powerBasis hH).basis_eq_pow, AdjoinRoot.powerBasis_gen, map_mul, map_pow,
    AdjoinRoot.mk_X]

/-- The rank of multiplication by S on K[X]/(H), written without subtraction. -/
theorem quotient_mul_rank_add_gcd_degree {K : Type*} [Field K] [DecidableEq K]
    (S H : K[X]) (hH : H ≠ 0) :
    Module.finrank K (LinearMap.range (LinearMap.mulLeft K (AdjoinRoot.mk H S))) +
        (EuclideanDomain.gcd S H).natDegree = H.natDegree := by
  let D := EuclideanDomain.gcd S H
  have hDH : D ∣ H := EuclideanDomain.gcd_dvd_right S H
  have hDS : D ∣ S := EuclideanDomain.gcd_dvd_left S H
  have hD : D ≠ 0 := fun hd => hH (EuclideanDomain.gcd_eq_zero_iff.mp hd).2
  have rootH : aeval (AdjoinRoot.root D) H = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hDH
  let π := (AdjoinRoot.liftHom H (AdjoinRoot.root D) rootH).toLinearMap
  have hπ (p : K[X]) : π (AdjoinRoot.mk H p) = AdjoinRoot.mk D p := by
    simp only [π, AlgHom.toLinearMap_apply, AdjoinRoot.liftHom_mk, AdjoinRoot.aeval_eq]
  have hπsur : Function.Surjective π := by
    intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    exact ⟨AdjoinRoot.mk H p, hπ p⟩
  have hker : LinearMap.ker π = LinearMap.range (LinearMap.mulLeft K (AdjoinRoot.mk H S)) := by
    ext z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [LinearMap.mem_ker, hπ, AdjoinRoot.mk_eq_zero]
    constructor
    · rintro ⟨q, rfl⟩
      have hBez : AdjoinRoot.mk H D =
          AdjoinRoot.mk H S * AdjoinRoot.mk H (EuclideanDomain.gcdA S H) := by
        simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
          using congrArg (AdjoinRoot.mk H) (EuclideanDomain.gcd_eq_gcd_ab S H)
      refine ⟨AdjoinRoot.mk H (EuclideanDomain.gcdA S H) * AdjoinRoot.mk H q, ?_⟩
      rw [LinearMap.mulLeft_apply, map_mul, hBez, mul_assoc]
    · rintro ⟨y, hy⟩
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
      change AdjoinRoot.mk H S * AdjoinRoot.mk H q = AdjoinRoot.mk H p at hy
      rw [← map_mul] at hy
      apply AdjoinRoot.mk_eq_zero.mp
      rw [← hπ, ← hy, hπ, map_mul, AdjoinRoot.mk_eq_zero.mpr hDS, zero_mul]
  letI : Module.Finite K (AdjoinRoot H) := (AdjoinRoot.powerBasis hH).finite
  have hdim := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπsur, finrank_top, hker,
      (AdjoinRoot.powerBasis hD).finrank, (AdjoinRoot.powerBasis hH).finrank] at hdim
  exact Nat.add_comm _ _ |>.trans hdim

/-- The kernel dimension equals the degree of the gcd, including its multiplicities. -/
theorem quotient_mul_nullity {K : Type*} [Field K] [DecidableEq K]
    (S H : K[X]) (hH : H ≠ 0) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk H S))) =
      (EuclideanDomain.gcd S H).natDegree := by
  letI : Module.Finite K (AdjoinRoot H) := (AdjoinRoot.powerBasis hH).finite
  have hu := (LinearMap.mulLeft K (AdjoinRoot.mk H S)).finrank_range_add_finrank_ker
  rw [(AdjoinRoot.powerBasis hH).finrank] at hu
  exact Nat.add_left_cancel (hu.trans (quotient_mul_rank_add_gcd_degree S H hH).symm)

/-- Manuscript modulus X^n - 1 in characteristic two. No squarefreeness hypothesis. -/
theorem binary_cyclic_rank (n : ℕ) (hn : n ≠ 0) (S : (ZMod 2)[X]) :
    Module.finrank (ZMod 2) (LinearMap.range
      (LinearMap.mulLeft (ZMod 2) (AdjoinRoot.mk (X ^ n - 1) S))) =
      n - (EuclideanDomain.gcd S (X ^ n - 1)).natDegree := by
  have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := by
    simpa only [map_one] using (monic_X_pow_sub_C (1 : ZMod 2) hn)
  have hdeg : (X ^ n - 1 : (ZMod 2)[X]).natDegree = n := by
    simpa only [map_one] using (natDegree_X_pow_sub_C (R := ZMod 2) (n := n) (r := 1))
  have hr := quotient_mul_rank_add_gcd_degree S (X ^ n - 1) hmon.ne_zero
  rw [hdeg] at hr
  omega

/-- The binary polynomial gcd is 1 precisely when multiplication is invertible. -/
theorem binary_cyclic_bijective_iff (n : ℕ) (S : (ZMod 2)[X]) :
    Function.Bijective (fun x : AdjoinRoot (X ^ n - 1 : (ZMod 2)[X]) =>
      AdjoinRoot.mk (X ^ n - 1) S * x) ↔
      EuclideanDomain.gcd S (X ^ n - 1) = 1 := by
  rw [quotient_mul_bijective_iff, ← EuclideanDomain.gcd_isUnit_iff]
  constructor
  · intro hu
    exact (binary_monic hu.ne_zero).eq_one_of_isUnit hu
  · intro h
    rw [h]
    exact isUnit_one

end FermatAudit

#print axioms FermatAudit.quotient_mul_bijective_iff
#print axioms FermatAudit.davis_common_factors
#print axioms FermatAudit.davis_gcd_eq
#print axioms FermatAudit.quotient_mul_range_is_shift_span
#print axioms FermatAudit.quotient_mul_rank_add_gcd_degree
#print axioms FermatAudit.quotient_mul_nullity
#print axioms FermatAudit.binary_cyclic_rank
#print axioms FermatAudit.binary_cyclic_bijective_iff
