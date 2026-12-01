import StandardGenerators
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The real embeddings of the concrete prime conductor cyclotomic field. -/

noncomputable section
namespace EvenFermat.Actual
open IntermediateField Polynomial

/-- The explicit complex primitive root used to define the real trace. -/
def zeta (r : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))

theorem zeta_primitive {r : ℕ} (hr : 0 < r) : IsPrimitiveRoot (zeta r) r :=
  Complex.isPrimitiveRoot_exp r hr.ne'

theorem zeta_power (r a : ℕ) : zeta r ^ a = Complex.exp ((angle r a : ℝ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  simp only [angle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  ring

theorem zeta_trace (r a : ℕ) :
    zeta r ^ a + (zeta r ^ a)⁻¹ = ((2 * Real.cos (angle r a) : ℝ) : ℂ) := by
  rw [zeta_power, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos]
  ring

/-- The ambient complex cyclotomic field. -/
def ComplexCyclotomic (r : ℕ) : IntermediateField ℚ ℂ := ℚ⟮zeta r⟯

def zetaIn (r : ℕ) : ComplexCyclotomic r := AdjoinSimple.gen ℚ (zeta r)

private def realInComplex : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom

/-- Inclusion of the real trace field into the complex cyclotomic field. -/
def realToCyclotomic (r : ℕ) : RealCyclotomic r →ₐ[ℚ] ComplexCyclotomic r :=
  (realInComplex.comp (RealCyclotomic r).val).codRestrict
    (ComplexCyclotomic r).toSubalgebra (fun x => by
      have h : RealCyclotomic r ≤ (ComplexCyclotomic r).comap realInComplex := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        change ((trace r : ℝ) : ℂ) ∈ ComplexCyclotomic r
        rw [trace, ← zeta_trace, pow_one]
        exact add_mem (zetaIn r).property (inv_mem (zetaIn r).property)
      exact h x.property)

theorem realToCyclotomic_alpha (r : ℕ) :
    realToCyclotomic r (alpha r) = zetaIn r + (zetaIn r)⁻¹ := by
  apply Subtype.ext
  change ((trace r : ℝ) : ℂ) = zeta r + (zeta r)⁻¹
  simpa only [trace, pow_one] using (zeta_trace r 1).symm

theorem alpha_integral {r : ℕ} (hr : 0 < r) : IsIntegral ℤ (alpha r) := by
  let f : RealCyclotomic r →ₐ[ℤ] ℂ := (realInComplex.comp (RealCyclotomic r).val).restrictScalars ℤ
  apply (isIntegral_algHom_iff f f.injective).mp
  change IsIntegral ℤ ((trace r : ℝ) : ℂ)
  rw [trace, ← zeta_trace, pow_one]
  have h := zeta_primitive hr
  have hinv : (zeta r)⁻¹ = zeta r ^ (r-1) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hr, h.pow_eq_one]
  rw [hinv]
  exact (h.isIntegral hr).add ((h.isIntegral hr).pow _)

theorem realCyclotomic_numberField {r : ℕ} (hr : 0 < r) : NumberField (RealCyclotomic r) := by
  let f : RealCyclotomic r →ₐ[ℤ] ℝ := (RealCyclotomic r).val.restrictScalars ℤ
  have hi : IsIntegral ℤ (trace r) := (alpha_integral hr).map f
  have h : IsIntegral ℚ (trace r) := hi.tower_top
  letI : FiniteDimensional ℚ (RealCyclotomic r) := IntermediateField.adjoin.finiteDimensional h
  exact NumberField.mk

instance realCyclotomic_numberField_of_prime {r : ℕ} [Fact r.Prime] : NumberField (RealCyclotomic r) :=
  realCyclotomic_numberField (Fact.out : r.Prime).pos

theorem zeta_integral_rat {r : ℕ} (hr : 0 < r) : IsIntegral ℚ (zeta r) :=
  ((zeta_primitive hr).isIntegral hr).tower_top

/-- The complex embedding sending the chosen primitive root to its a-th power. -/
def complexEmbedding {r : ℕ} [Fact r.Prime] (hr : 0 < r) (a : ℕ) (ha : a % r ≠ 0) :
    ComplexCyclotomic r →ₐ[ℚ] ℂ :=
  (algHomAdjoinIntegralEquiv ℚ (zeta_integral_rat hr)).symm ⟨zeta r ^ a, by
    have hprim := zeta_primitive hr
    have hcoprime := (Fact.out : r.Prime).coprime_iff_not_dvd.mpr
      (fun h => ha (Nat.dvd_iff_mod_eq_zero.mp h))
    have ha' := hprim.pow_of_coprime a hcoprime.symm
    apply mem_aroots.mpr
    refine ⟨minpoly.ne_zero (zeta_integral_rat hr), ?_⟩
    rw [← cyclotomic_eq_minpoly_rat hprim hr, cyclotomic_eq_minpoly_rat ha' hr]
    exact minpoly.aeval ℚ (zeta r ^ a)⟩

theorem complexEmbedding_zeta {r : ℕ} [Fact r.Prime] (hr : 0 < r)
    (a : ℕ) (ha : a % r ≠ 0) :
    complexEmbedding hr a ha (zetaIn r) = zeta r ^ a :=
  algHomAdjoinIntegralEquiv_symm_apply_gen _ _ _

theorem complexEmbedding_alpha {r : ℕ} [Fact r.Prime] (hr : 0 < r)
    (a : ℕ) (ha : a % r ≠ 0) :
    complexEmbedding hr a ha (realToCyclotomic r (alpha r)) =
      ((2 * Real.cos (angle r a) : ℝ) : ℂ) := by
  rw [realToCyclotomic_alpha, map_add, map_inv₀, complexEmbedding_zeta, zeta_trace]

private theorem restrict_isReal {r : ℕ} (f : RealCyclotomic r →ₐ[ℚ] ℂ)
    (hf : f (alpha r) ∈ realInComplex.fieldRange) (x : RealCyclotomic r) :
    f x ∈ realInComplex.fieldRange := by
  refine IntermediateField.adjoin_induction ℚ
    (p := fun y hy => f ⟨y, hy⟩ ∈ realInComplex.fieldRange) ?_ ?_ ?_ ?_ ?_ x.property
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hf
  · intro y
    change f (algebraMap ℚ (RealCyclotomic r) y) ∈ realInComplex.fieldRange
    rw [f.commutes]
    exact IntermediateField.algebraMap_mem _ _
  · intro a b ha hb hfa hfb
    change f ((⟨a, ha⟩ : RealCyclotomic r) + ⟨b, hb⟩) ∈ realInComplex.fieldRange
    exact (map_add f _ _).symm ▸ add_mem hfa hfb
  · intro a ha hfa
    change f (⟨a, ha⟩ : RealCyclotomic r)⁻¹ ∈ realInComplex.fieldRange
    exact (map_inv₀ f _).symm ▸ inv_mem hfa
  · intro a b ha hb hfa hfb
    change f ((⟨a, ha⟩ : RealCyclotomic r) * ⟨b, hb⟩) ∈ realInComplex.fieldRange
    exact (map_mul f _ _).symm ▸ mul_mem hfa hfb

private def realRangeEquiv : ℝ ≃+* realInComplex.fieldRange :=
  RingEquiv.ofBijective Complex.ofRealHom.rangeRestrictField
    Complex.ofRealHom.rangeRestrictField_bijective

/-- Restriction of the cyclotomic embedding to the real trace field. -/
def realEmbedding {r : ℕ} [Fact r.Prime] (hr : 0 < r) (a : ℕ) (ha : a % r ≠ 0) :
    RealCyclotomic r →+* ℝ :=
  realRangeEquiv.symm.toRingHom.comp
    (((complexEmbedding hr a ha).comp (realToCyclotomic r)).codRestrict
      realInComplex.fieldRange.toSubalgebra (restrict_isReal _ (by
        change complexEmbedding hr a ha (realToCyclotomic r (alpha r)) ∈ realInComplex.fieldRange
        rw [complexEmbedding_alpha]
        exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩))).toRingHom

theorem realEmbedding_alpha {r : ℕ} [Fact r.Prime] (hr : 0 < r) (a : ℕ) (ha : a % r ≠ 0) :
    realEmbedding hr a ha (alpha r) = 2 * Real.cos (angle r a) := by
  apply realRangeEquiv.injective
  change realRangeEquiv (realRangeEquiv.symm _) = realRangeEquiv _
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  exact complexEmbedding_alpha hr a ha

private theorem realEmbedding_ext {r : ℕ} {f g : RealCyclotomic r →+* ℝ}
    (h : f (alpha r) = g (alpha r)) : f = g := by
  suffices f.toRatAlgHom = g.toRatAlgHom from congrArg AlgHom.toRingHom this
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact h

/-- Every real embedding is the restriction of a cyclotomic embedding. -/
theorem realEmbedding_exhaustive {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (f : RealCyclotomic r →+* ℝ) :
    ∃ (a : ℕ) (ha : a % r ≠ 0), f = realEmbedding (by omega) a ha := by
  have hr0 : 0 < r := by omega
  letI : NeZero r := ⟨hr0.ne'⟩
  letI : Algebra (RealCyclotomic r) (ComplexCyclotomic r) :=
    (realToCyclotomic r).toRingHom.toAlgebra
  letI : IsScalarTower ℚ (RealCyclotomic r) (ComplexCyclotomic r) :=
    IsScalarTower.of_algebraMap_eq (fun q => ((realToCyclotomic r).commutes q).symm)
  letI : FiniteDimensional ℚ (ComplexCyclotomic r) :=
    IntermediateField.adjoin.finiteDimensional (zeta_integral_rat hr0)
  letI : Algebra.IsAlgebraic ℚ (ComplexCyclotomic r) := Algebra.IsAlgebraic.of_finite _ _
  letI : Algebra.IsAlgebraic (RealCyclotomic r) (ComplexCyclotomic r) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (RealCyclotomic r)
  obtain ⟨g, hg⟩ := (IsAlgClosed.surjective_restrictDomain_of_isAlgebraic
    (K := ℚ) (L := RealCyclotomic r) (M := ℂ) (E := ComplexCyclotomic r))
    (realInComplex.comp f.toRatAlgHom)
  have hprim := zeta_primitive hr0
  have hpow : g (zetaIn r) ^ r = 1 := by
    rw [← map_pow, ← map_one g]
    apply congrArg g
    apply (ComplexCyclotomic r).val.injective
    simpa only [map_pow, map_one] using hprim.pow_eq_one
  obtain ⟨a, ha, hga⟩ := hprim.eq_pow_of_pow_eq_one hpow
  have ha' : a % r ≠ 0 := by
    rw [Nat.mod_eq_of_lt ha]
    intro hzero
    have hg1 : g (zetaIn r) = g 1 := by simpa [hzero] using hga.symm
    have hz1 : zeta r = 1 := congrArg (fun x : ComplexCyclotomic r => (x : ℂ)) (g.injective hg1)
    have hd := (hprim.pow_eq_one_iff_dvd 1).mp (by rw [hz1, one_pow])
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
  refine ⟨a, ha', realEmbedding_ext ?_⟩
  have h := DFunLike.congr_fun hg (alpha r)
  change g (realToCyclotomic r (alpha r)) = (f (alpha r) : ℂ) at h
  rw [realToCyclotomic_alpha, map_add, map_inv₀, ← hga, zeta_trace] at h
  rw [realEmbedding_alpha]
  exact Complex.ofReal_inj.mp h.symm

/-- Equality of traces is exactly equality of the roots up to inversion. -/
private theorem eq_or_mul_eq_one_of_trace_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x + x⁻¹ = y + y⁻¹) : x = y ∨ x * y = 1 := by
  have hz : (x-y)*(x*y-1) = 0 := by
    calc
      _ = ((x+x⁻¹)-(y+y⁻¹))*(x*y) := by field_simp [hx, hy]; ring
      _ = 0 := by rw [h, sub_self, zero_mul]
  simpa only [sub_eq_zero] using mul_eq_zero.mp hz

private theorem zeta_power_eq_iff {r : ℕ} (hr : 0 < r) (a b : ℕ) :
    zeta r ^ a = zeta r ^ b ↔ a % r = b % r := by
  have ho : IsOfFinOrder (zeta r) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, (zeta_primitive hr).pow_eq_one⟩
  rw [ho.pow_eq_pow_iff_modEq, ← (zeta_primitive hr).eq_orderOf]
  rfl

private theorem zeta_product_eq_one_of_residues {r : ℕ} (hr : 0 < r)
    {a b : ℕ} (hab : a % r + b % r = r) : zeta r ^ a * zeta r ^ b = 1 := by
  rw [← pow_add, (zeta_primitive hr).pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod, hab, Nat.mod_self]

private theorem realEmbedding_eq_of_residues {r : ℕ} [Fact r.Prime] (hr : 0 < r)
    {a b : ℕ} (ha : a % r ≠ 0) (hb : b % r ≠ 0)
    (h : a % r = b % r ∨ a % r + b % r = r) :
    realEmbedding hr a ha = realEmbedding hr b hb := by
  apply realEmbedding_ext
  rw [realEmbedding_alpha, realEmbedding_alpha]
  apply Complex.ofReal_inj.mp
  rw [← zeta_trace, ← zeta_trace]
  rcases h with h | h
  · rw [(zeta_power_eq_iff hr a b).mpr h]
  · have hh := zeta_product_eq_one_of_residues hr h
    have he : (zeta r ^ a)⁻¹ = zeta r ^ b := inv_eq_of_mul_eq_one_right hh
    have he' : (zeta r ^ b)⁻¹ = zeta r ^ a := inv_eq_of_mul_eq_one_left hh
    rw [he, he', add_comm]

/-- The real embeddings are enumerated by the half orbit of the primitive root 2. -/
def embeddingEnumeration {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hp : primitiveTwo r) :
    EmbeddingEnumeration r := by
  have hr0 : 0 < r := by omega
  let f : Fin (half r) → (RealCyclotomic r →+* ℝ) :=
    fun j => realEmbedding hr0 (2^j.val) (twoResidue_ne_zero hr j.val)
  have hinj : Function.Injective f := by
    intro j k hjk
    have h := congrArg (fun g : RealCyclotomic r →+* ℝ => g (alpha r)) hjk
    change realEmbedding _ _ _ (alpha r) = realEmbedding _ _ _ (alpha r) at h
    rw [realEmbedding_alpha, realEmbedding_alpha] at h
    have he := Complex.ofReal_inj.mpr h
    rw [← zeta_trace, ← zeta_trace] at he
    have hnz (a : ℕ) : zeta r ^ a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hk' (v : Fin (half r)) : v.val < orderOf (2 : ZMod r) := by
      rw [show orderOf (2 : ZMod r) = r-1 from hp]
      have := v.isLt
      unfold half at this
      omega
    rcases eq_or_mul_eq_one_of_trace_eq (hnz _) (hnz _) he with hsame | hopp
    · apply Fin.ext
      have hmod := (zeta_power_eq_iff hr0 (2^j.val) (2^k.val)).mp hsame
      have hz : ((2^j.val : ℕ) : ZMod r) = ((2^k.val : ℕ) : ZMod r) :=
        (ZMod.eq_iff_modEq_nat r).mpr hmod
      push_cast at hz
      exact pow_injOn_Iio_orderOf (hk' j) (hk' k) hz
    · rw [← pow_add, (zeta_primitive hr0).pow_eq_one_iff_dvd] at hopp
      have hz : ((2^j.val + 2^k.val : ℕ) : ZMod r) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hopp
      push_cast at hz
      have hz' : (2 : ZMod r)^j.val = (2 : ZMod r)^(k.val+half r) := by
        rw [pow_add, eulerTwo hr (primitiveTwo_permitted hr hp), mul_neg_one]
        exact eq_neg_of_add_eq_zero_left hz
      have hk'' : k.val + half r < orderOf (2 : ZMod r) := by
        rw [show orderOf (2 : ZMod r) = r-1 from hp]
        have := k.isLt
        unfold half at *
        omega
      have hh := pow_injOn_Iio_orderOf (hk' j) hk'' hz'
      have := j.isLt
      omega
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨a, ha, rfl⟩ := realEmbedding_exhaustive hr g
    obtain ⟨k, hk, hh⟩ := signed_representative hr hp a ha
    exact ⟨⟨k, hk⟩, (realEmbedding_eq_of_residues hr0 ha (twoResidue_ne_zero hr k) hh).symm⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j => realEmbedding_alpha hr0 _ _⟩

end EvenFermat.Actual

#print axioms EvenFermat.Actual.realEmbedding_exhaustive
#print axioms EvenFermat.Actual.embeddingEnumeration
