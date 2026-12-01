import ActualCyclotomic

/-! The cyclic span of the signature vectors in the polynomial quotient. -/
noncomputable section
namespace EvenFermat.Actual
open Polynomial
open scoped BigOperators

/-- A sign bit flips under multiplication of the residue by -1. -/
theorem threshold_complement {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hc : permitted r) (j : ℕ) :
    threshold r (j + half r) = threshold r j + 1 := by
  letI : NeZero r := ⟨by omega⟩
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  have hp : (2 : ZMod r)^(j+half r) = -((2 : ZMod r)^j) := by
    rw [pow_add, eulerTwo hr hc, mul_neg, mul_one]
  have hval (k : ℕ) : ((2 : ZMod r)^k).val = 2^k % r := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.val_natCast r (2^k))
  have hne : (2 : ZMod r)^j ≠ 0 := by
    intro hz
    have hv := hval j
    rw [hz, ZMod.val_zero] at hv
    exact twoResidue_ne_zero hr j hv.symm
  letI : NeZero ((2 : ZMod r)^j) := ⟨hne⟩
  have he : 2^(j+half r) % r = r - 2^j % r := by
    rw [← hval (j+half r), hp, ZMod.val_neg_of_ne_zero, hval]
  have hv : 2^j % r < r := Nat.mod_lt _ (by omega)
  have hv0 : 0 < 2^j % r := Nat.pos_of_ne_zero (twoResidue_ne_zero hr j)
  unfold threshold
  rw [he]
  by_cases h : half r < 2^j % r
  · have h' : ¬ half r < r - 2^j % r := by unfold half at *; omega
    simp [h, h', CharTwo.add_self_eq_zero]
  · have h' : half r < r - 2^j % r := by unfold half at *; omega
    simp [h, h']

def edge (t : ℕ → F2) (j : ℕ) : F2 := t (j+1) + t j

theorem edge_periodic {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hc : permitted r) (j : ℕ) :
    edge (threshold r) (j+half r) = edge (threshold r) j := by
  have h : j+half r+1 = (j+1)+half r := by omega
  unfold edge
  rw [h, threshold_complement hr hc (j+1), threshold_complement hr hc j]
  have htwo : (1 : F2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  calc
    _ = (threshold r (j+1) + threshold r j) + (1 + 1) := by ac_rfl
    _ = _ := by rw [htwo, add_zero]

def modulus (n : ℕ) : BinPoly := X^n-1
abbrev CyclicQuotient (n : ℕ) := AdjoinRoot (modulus n)

theorem modulus_degree (n : ℕ) : (modulus n).natDegree = n := by
  simpa only [modulus, map_one] using
    (natDegree_X_pow_sub_C (R := F2) (n := n) (r := 1))

theorem modulus_nonzero {n : ℕ} (hn : n ≠ 0) : modulus n ≠ 0 := by
  have hmon : (modulus n).Monic := by
    simpa only [modulus, map_one] using (monic_X_pow_sub_C (1 : F2) hn)
  exact hmon.ne_zero

def cyclicBasis (n : ℕ) (hn : n ≠ 0) : Basis (Fin n) F2 (CyclicQuotient n) :=
  (AdjoinRoot.powerBasis (modulus_nonzero hn)).basis.reindex (finCongr (modulus_degree n))

def coordinates (n : ℕ) (hn : n ≠ 0) : (Fin n → F2) ≃ₗ[F2] CyclicQuotient n :=
  (cyclicBasis n hn).equivFun.symm

theorem cyclicBasis_apply (n : ℕ) (hn : n ≠ 0) (i : Fin n) :
    cyclicBasis n hn i = AdjoinRoot.mk (modulus n) (X^i.val) := by
  unfold cyclicBasis
  rw [Basis.reindex_apply, (AdjoinRoot.powerBasis (modulus_nonzero hn)).basis_eq_pow,
    AdjoinRoot.powerBasis_gen, map_pow, AdjoinRoot.mk_X]
  rfl

/-- Coordinates are exactly polynomial coefficients in the natural power basis. -/
theorem coordinates_series (n : ℕ) (hn : n ≠ 0) (s : ℕ → F2) :
    coordinates n hn (fun i => s i.val) = AdjoinRoot.mk (modulus n) (halfPoly s n) := by
  unfold coordinates
  rw [Basis.equivFun_symm_apply]
  simp only [cyclicBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  unfold halfPoly
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  rfl

/-- Shift formula before taking the quotient (including both endpoints). -/
theorem halfPoly_shift (s : ℕ → F2) (n : ℕ) :
    X * halfPoly (fun j => s (j+1)) n =
      halfPoly s n - C (s 0) + C (s n)*X^n := by
  induction n with
  | zero => simp [halfPoly]
  | succ n ih =>
    rw [show halfPoly (fun j => s (j+1)) (n+1) =
          halfPoly (fun j => s (j+1)) n + C (s (n+1))*X^n by
          simp [halfPoly, Finset.sum_range_succ],
        show halfPoly s (n+1) = halfPoly s n + C (s n)*X^n by
          simp [halfPoly, Finset.sum_range_succ], mul_add, ih, pow_succ]
    ring

def qX (n : ℕ) : CyclicQuotient n := AdjoinRoot.mk (modulus n) X

theorem qX_pow (n : ℕ) : qX n ^ n = 1 := by
  have hz := (AdjoinRoot.mk_self (f := modulus n))
  unfold modulus at hz
  rw [map_sub, map_pow, map_one, sub_eq_zero] at hz
  exact hz

def shiftedSeries (n : ℕ) (s : ℕ → F2) (k : ℕ) : CyclicQuotient n :=
  AdjoinRoot.mk (modulus n) (halfPoly (fun j => s (j+k)) n)

theorem shift_mul (n : ℕ) (s : ℕ → F2) (periodic : ∀ j, s (j+n) = s j)
    (k : ℕ) : qX n * shiftedSeries n s (k+1) = shiftedSeries n s k := by
  have h := congrArg (AdjoinRoot.mk (modulus n)) (halfPoly_shift (fun j => s (j+k)) n)
  have he : (fun j : ℕ => s (j+1+k)) = (fun j : ℕ => s (j+(k+1))) := by
    funext j; congr 1; omega
  rw [he] at h
  simp only [map_mul, map_add, map_sub, map_pow, zero_add] at h
  have hk : s (n+k) = s k := by rw [Nat.add_comm, periodic]
  rw [hk, show (AdjoinRoot.mk (modulus n) X)^n = 1 from qX_pow n, mul_one, sub_add_cancel] at h
  exact h

theorem shift_mul_power (n : ℕ) (s : ℕ → F2) (periodic : ∀ j, s (j+n) = s j)
    (k : ℕ) : qX n ^ k * shiftedSeries n s k = shiftedSeries n s 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, shift_mul n s periodic, ih]

theorem shift_reverse (n : ℕ) (s : ℕ → F2) (periodic : ∀ j, s (j+n) = s j)
    (k : ℕ) (hk : k ≤ n) : shiftedSeries n s k = qX n ^ (n-k)*shiftedSeries n s 0 := by
  calc
    shiftedSeries n s k = qX n ^ n * shiftedSeries n s k := by rw [qX_pow, one_mul]
    _ = qX n ^ (n-k) * (qX n ^ k * shiftedSeries n s k) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = _ := by rw [shift_mul_power n s periodic]

/-- Inverse and forward cyclic shifts enumerate the same set. -/
theorem shift_range_eq (n : ℕ) (s : ℕ → F2)
    (periodic : ∀ j, s (j+n) = s j) :
    Set.range (fun k : Fin n => shiftedSeries n s k.val) =
      Set.range (fun k : Fin n => qX n ^ k.val * shiftedSeries n s 0) := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [hk]
    · refine ⟨⟨n-k.val, by omega⟩, ?_⟩
      exact (shift_reverse n s periodic k.val (by omega)).symm
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [hk]
    · refine ⟨⟨n-k.val, by omega⟩, ?_⟩
      change shiftedSeries n s (n-k.val) = qX n ^ k.val * shiftedSeries n s 0
      rw [shift_reverse n s periodic (n-k.val) (by omega), show n-(n-k.val)=k.val by omega]

/-- The signature span maps to the image of multiplication by the signature polynomial. -/
theorem actualSpan_map_eq_mulRange {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) (e : EmbeddingEnumeration r) :
    Submodule.map (coordinates (half r) (by unfold half; omega)).toLinearMap (actualSignatureSpan r e) =
      LinearMap.range (LinearMap.mulLeft F2 (AdjoinRoot.mk (modulus (half r)) (signaturePolynomial r))) := by
  let n := half r
  have hn : n ≠ 0 := by dsimp [n, half]; omega
  let s := edge (threshold r)
  have hper : ∀ j, s (j+n) = s j := edge_periodic hr (primitiveTwo_permitted hr hp)
  have hS : halfPoly s n = signaturePolynomial r := rfl
  have hbase : shiftedSeries n s 0 = AdjoinRoot.mk (modulus n) (signaturePolynomial r) := by
    simp [shiftedSeries, hS]
  rw [actual_span_eq_edges hr e, Submodule.map_span, ← Set.range_comp,
    FermatAudit.quotient_mul_range_is_shift_span _ _ (modulus_nonzero hn)]
  apply congrArg (Submodule.span F2)
  calc
    _ = Set.range (fun k : Fin n => shiftedSeries n s k.val) := by
      apply congrArg Set.range
      funext k
      exact coordinates_series n hn (fun j => s (j+k.val))
    _ = Set.range (fun k : Fin n => qX n ^ k.val * shiftedSeries n s 0) :=
      shift_range_eq n s hper
    _ = _ := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨Fin.cast (modulus_degree n).symm k, ?_⟩
        simp only [Fin.coe_cast, map_mul, map_pow, hbase, qX, mul_comm]
      · rintro ⟨k, rfl⟩
        refine ⟨Fin.cast (modulus_degree n) k, ?_⟩
        simp only [Fin.coe_cast, map_mul, map_pow, hbase, qX, mul_comm]

/-- The concrete generators have full signature span precisely when the gcd test holds. -/
theorem actual_full_iff_gcd {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) (e : EmbeddingEnumeration r) :
    actualSignatureSpan r e = ⊤ ↔ gcdTest r := by
  let n := half r
  have hn : n ≠ 0 := by dsimp [n, half]; omega
  let f := coordinates n hn
  have hm := actualSpan_map_eq_mulRange hr hp e
  have full : Submodule.map f.toLinearMap (actualSignatureSpan r e) = ⊤ ↔ actualSignatureSpan r e = ⊤ := by
    constructor
    · intro h
      apply top_unique
      intro v _
      have hv : f v ∈ Submodule.map f.toLinearMap (actualSignatureSpan r e) := by rw [h]; trivial
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv
      exact f.injective hwv ▸ hw
    · intro h
      rw [h, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr f.surjective
  rw [← full, hm, LinearMap.range_eq_top]
  change Function.Surjective (LinearMap.mulLeft F2 (AdjoinRoot.mk (modulus n) (signaturePolynomial r))) ↔ gcdTest r
  letI : Module.Finite F2 (CyclicQuotient n) := (AdjoinRoot.powerBasis (modulus_nonzero hn)).finite
  change Function.Surjective (LinearMap.mulLeft F2 (AdjoinRoot.mk (modulus n) (signaturePolynomial r))) ↔
    IsCoprime (signaturePolynomial r) (modulus n)
  constructor
  · intro h
    apply (FermatAudit.quotient_mul_bijective_iff (signaturePolynomial r) (modulus n)).mp
    exact ⟨LinearMap.injective_iff_surjective.mpr h, h⟩
  · intro h
    exact ((FermatAudit.quotient_mul_bijective_iff (signaturePolynomial r) (modulus n)).mpr h).2

end EvenFermat.Actual

#print axioms EvenFermat.Actual.threshold_complement
#print axioms EvenFermat.Actual.actualSpan_map_eq_mulRange
#print axioms EvenFermat.Actual.actual_full_iff_gcd
