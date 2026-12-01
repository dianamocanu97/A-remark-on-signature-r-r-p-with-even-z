import RealEmbeddings
import Mathlib.NumberTheory.Cyclotomic.Rat
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The degrees of the complex cyclotomic field and its real trace field. -/

noncomputable section
namespace EvenFermat.Actual
open IntermediateField Polynomial

theorem zetaIn_primitive {r : ℕ} (hr : 0 < r) : IsPrimitiveRoot (zetaIn r) r :=
  IsPrimitiveRoot.of_map_of_injective (zeta_primitive hr) (ComplexCyclotomic r).val.injective

theorem adjoin_zetaIn_eq_top (r : ℕ) : ℚ⟮zetaIn r⟯ = ⊤ := by
  apply IntermediateField.map_injective (ComplexCyclotomic r).val
  change IntermediateField.lift (ℚ⟮zetaIn r⟯) =
    IntermediateField.lift (⊤ : IntermediateField ℚ (ComplexCyclotomic r))
  rw [lift_adjoin_simple, lift_top]
  rfl

theorem complexCyclotomic_isCyclotomicExtension {r : ℕ} (hr : 0 < r) :
    IsCyclotomicExtension {⟨r, hr⟩} ℚ (ComplexCyclotomic r) := by
  apply (IsCyclotomicExtension.iff_singleton ⟨r, hr⟩ ℚ (ComplexCyclotomic r)).mpr
  refine ⟨⟨zetaIn r, zetaIn_primitive hr⟩, ?_⟩
  intro x
  have h : Algebra.adjoin ℚ ({zetaIn r} : Set (ComplexCyclotomic r)) = ⊤ := by
    have hi : IsIntegral ℚ (zetaIn r) :=
      (isIntegral_algHom_iff (ComplexCyclotomic r).val (ComplexCyclotomic r).val.injective).mp
        (zeta_integral_rat hr)
    rw [← adjoin_simple_toSubalgebra_of_integral hi, adjoin_zetaIn_eq_top]
    rfl
  have hsub : ({zetaIn r} : Set (ComplexCyclotomic r)) ⊆ {b | b ^ r = 1} :=
    Set.singleton_subset_iff.mpr (zetaIn_primitive hr).pow_eq_one
  have hx : x ∈ Algebra.adjoin ℚ ({zetaIn r} : Set (ComplexCyclotomic r)) := by
    rw [h]
    trivial
  exact Algebra.adjoin_mono hsub hx

private theorem zeta_im (r : ℕ) : (zeta r).im = Real.sin (angle r 1) := by
  rw [← pow_one (zeta r), zeta_power, Complex.exp_mul_I]
  simp [Complex.add_im, Complex.mul_I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem complexCyclotomic_finrank {r : ℕ} [Fact r.Prime] :
    Module.finrank ℚ (ComplexCyclotomic r) = r-1 := by
  have hp : r.Prime := Fact.out
  rw [ComplexCyclotomic, IntermediateField.adjoin.finrank (zeta_integral_rat hp.pos),
    ← cyclotomic_eq_minpoly_rat (zeta_primitive hp.pos) hp.pos, natDegree_cyclotomic,
    Nat.totient_prime hp]

theorem realCyclotomic_finrank {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) :
    Module.finrank ℚ (RealCyclotomic r) = half r := by
  let F := RealCyclotomic r
  let K := ComplexCyclotomic r
  have hr0 : 0 < r := by omega
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (zeta_integral_rat hr0)
  letI : Algebra F K := (realToCyclotomic r).toRingHom.toAlgebra
  letI : IsScalarTower ℚ F K :=
    IsScalarTower.of_algebraMap_eq (fun q => ((realToCyclotomic r).commutes q).symm)
  have htop : F⟮zetaIn r⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top (F := ℚ) (adjoin_zetaIn_eq_top r)
  let p : F[X] := C 1 * X^2 + C (-alpha r) * X + C 1
  have hpdeg : p.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hpne : p ≠ 0 := fun hp => by rw [hp, natDegree_zero] at hpdeg; omega
  have hroot : aeval (zetaIn r) p = 0 := by
    simp only [p, aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      eval₂_neg, eval₂_one, map_one, map_neg, one_mul]
    rw [eval₂_C]
    change zetaIn r ^ 2 + -(realToCyclotomic r (alpha r)) * zetaIn r + 1 = 0
    rw [realToCyclotomic_alpha]
    have hz : zetaIn r ≠ 0 := (zetaIn_primitive hr0).ne_zero hr0.ne'
    field_simp [hz]
    ring
  have hiQ : IsIntegral ℚ (zetaIn r) :=
    (isIntegral_algHom_iff (ComplexCyclotomic r).val (ComplexCyclotomic r).val.injective).mp
      (zeta_integral_rat hr0)
  have hi : IsIntegral F (zetaIn r) := hiQ.tower_top
  have hl : 2 ≤ (minpoly F (zetaIn r)).natDegree := by
    apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨x, hx⟩
    have he := congrArg (fun z : K => (z : ℂ).im) hx
    change ((x : ℝ) : ℂ).im = (zeta r).im at he
    rw [Complex.ofReal_im, zeta_im] at he
    exact base_sine_ne_zero hr he.symm
  have hu := (natDegree_le_of_dvd (minpoly.dvd F (zetaIn r) hroot) hpne).trans_eq hpdeg
  have htwo : Module.finrank F K = 2 := by
    rw [← finrank_top', ← htop, IntermediateField.adjoin.finrank hi]
    exact le_antisymm hu hl
  have he := Module.finrank_mul_finrank ℚ F K
  rw [htwo, complexCyclotomic_finrank] at he
  change Module.finrank ℚ F * 2 = r-1 at he
  change Module.finrank ℚ F = (r-1)/2
  omega

instance complexCyclotomic_numberField {r : ℕ} [Fact r.Prime] :
    NumberField (ComplexCyclotomic r) := by
  letI : FiniteDimensional ℚ (ComplexCyclotomic r) :=
    IntermediateField.adjoin.finiteDimensional (zeta_integral_rat (Fact.out : r.Prime).pos)
  exact NumberField.mk

end EvenFermat.Actual

#print axioms EvenFermat.Actual.realCyclotomic_finrank
