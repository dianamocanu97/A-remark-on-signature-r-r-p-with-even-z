import CyclicSpan

/-! The standard family of circular generators and the family indexed by powers of 2. -/
noncomputable section
namespace EvenFermat.Actual
open scoped BigOperators

/-- Actual equality in the embedded real field, using the identity embedding. -/
theorem circularValue_sin (r a : ℕ) :
    (circularValue r a : ℝ) * Real.sin (angle r 1) = Real.sin (angle r a) := by
  let f : RealCyclotomic r →+* ℝ := (RealCyclotomic r).subtype
  have h : (circularValue r a : ℝ) = U (trace r) a := map_U f (alpha r) a
  rw [h, trace, U_sin]
  congr 1
  unfold angle
  ring

theorem base_sine_ne_zero {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) :
    Real.sin (angle r 1) ≠ 0 := by
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  exact (sin_threshold hr ho (a := 1) (by rw [Nat.mod_eq_of_lt (by omega : 1 < r)]; decide)).1

theorem circularValue_ne_zero {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    {a : ℕ} (ha : a % r ≠ 0) : circularValue r a ≠ 0 := by
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  intro hz
  have h := circularValue_sin r a
  rw [hz] at h
  have hzero : Real.sin (angle r a) = 0 := by simpa using h.symm
  exact (sin_threshold hr ho ha).1 hzero

theorem circularValue_mod_eq {r a b : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hab : a % r = b % r) : circularValue r a = circularValue r b := by
  apply Subtype.ext
  apply mul_right_cancel₀ (base_sine_ne_zero hr)
  rw [circularValue_sin, circularValue_sin, sin_angle_mod (by omega : r ≠ 0) a,
    sin_angle_mod (by omega : r ≠ 0) b, hab]

theorem circularValue_mod_neg {r a b : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hab : a % r + b % r = r) : circularValue r a = -circularValue r b := by
  apply Subtype.ext
  apply mul_right_cancel₀ (base_sine_ne_zero hr)
  change (circularValue r a : ℝ) * Real.sin (angle r 1) =
    -(circularValue r b : ℝ) * Real.sin (angle r 1)
  rw [neg_mul, circularValue_sin, circularValue_sin,
    sin_angle_mod (by omega : r ≠ 0) a, sin_angle_mod (by omega : r ≠ 0) b]
  have hR : ((a%r : ℕ) : ℝ) + ((b%r : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hab
  have hcast : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have he : angle r (a%r) = 2*Real.pi-angle r (b%r) := by
    unfold angle
    field_simp [hcast]
    linear_combination 2*Real.pi*hR
  rw [he, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
  ring

theorem negBit_neg {x : ℝ} (hx : x ≠ 0) : negBit (-x) = negBit x + 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [negBit, h, not_lt_of_ge (neg_nonneg.mpr h.le), CharTwo.add_self_eq_zero]
  · simp [negBit, neg_neg_of_pos h, not_lt_of_ge h.le]

/-- Exhaustion of the nonzero residues. Proof by counting the injective powers
of 2 in the finite field, not an assumed signature-rank statement. -/
theorem residue_power_cover {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (hp : primitiveTwo r)
    (a : ℕ) (ha : a%r ≠ 0) : ∃ k < r-1, 2^k%r = a%r := by
  classical
  letI : NeZero r := ⟨by omega⟩
  let f : ℕ → ZMod r := fun k => (2 : ZMod r)^k
  have hval (k : ℕ) : (f k).val = 2^k%r := by
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using (ZMod.val_natCast r (2^k))
  let A := (Finset.range (r-1)).image f
  let B := (Finset.univ : Finset (ZMod r)).erase 0
  have hsub : A ⊆ B := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro hzero
    have he := hval k
    rw [hzero, ZMod.val_zero] at he
    exact twoResidue_ne_zero hr k he.symm
  have hA : A.card = r-1 := by
    dsimp [A]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    have hporder : orderOf (2 : ZMod r) = r-1 := hp
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod r))
    · change i < orderOf (2 : ZMod r)
      rw [hporder]
      exact Finset.mem_range.mp hi
    · change j < orderOf (2 : ZMod r)
      rw [hporder]
      exact Finset.mem_range.mp hj
    · exact he
  have hB : B.card = r-1 := by simp [B, ZMod.card]
  have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  have haz : (a : ZMod r) ≠ 0 := by
    intro h
    exact ha (by simpa [ZMod.val_natCast] using congrArg ZMod.val h)
  have hb : (a : ZMod r) ∈ B := Finset.mem_erase.mpr ⟨haz, Finset.mem_univ _⟩
  rw [← hAB] at hb
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hb
  refine ⟨k, Finset.mem_range.mp hk, ?_⟩
  rw [← hval k, he, ZMod.val_natCast]

/-- The half orbit is exhaustive up to sign. -/
theorem signed_representative {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) (a : ℕ) (ha : a%r ≠ 0) :
    ∃ k < half r, a%r = 2^k%r ∨ a%r + 2^k%r = r := by
  letI : NeZero r := ⟨by omega⟩
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := r)).2 (by omega)
  have hc := primitiveTwo_permitted hr hp
  obtain ⟨k,hk,hval⟩ := residue_power_cover hr hp a ha
  by_cases hkn : k < half r
  · exact ⟨k,hkn,Or.inl hval.symm⟩
  · let j := k-half r
    have hj : j < half r := by dsimp [j, half] at *; omega
    have he : k = j+half r := by dsimp [j]; omega
    have hpw : (2 : ZMod r)^k = -((2 : ZMod r)^j) := by
      rw [he, pow_add, eulerTwo hr hc, mul_neg, mul_one]
    have hnon : (2 : ZMod r)^j ≠ 0 := by
      intro hz
      have h := congrArg ZMod.val hz
      apply twoResidue_ne_zero hr j
      rw [← ZMod.val_natCast r (2^j)]
      push_cast
      exact h.trans ZMod.val_zero
    letI : NeZero ((2 : ZMod r)^j) := ⟨hnon⟩
    have hv (m : ℕ) : ((2 : ZMod r)^m).val = 2^m%r := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.val_natCast r (2^m))
    have hres : 2^k%r = r-2^j%r := by rw [← hv k,hpw,ZMod.val_neg_of_ne_zero,hv]
    exact ⟨j,hj,Or.inr (by have hlt := Nat.mod_lt (2^j) (show 0 < r by omega); omega)⟩

/-- The vector of all negative signs is supplied by the nth power generator. -/
theorem last_signature {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) (e : EmbeddingEnumeration r) :
    signature r e (2^half r) = fun _ => 1 := by
  rw [signature_power hr e]
  funext j
  change threshold r (j.val+half r)+threshold r j.val = 1
  rw [threshold_complement hr (primitiveTwo_permitted hr hp), add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- Actual circular generator family, indexed by all nonzero residues.
    Its redundancy (all lifts of residues, both signs) is intentional. -/
def standardSignatureSpan (r : ℕ) (e : EmbeddingEnumeration r) :
    Submodule F2 (Fin (half r) → F2) :=
  Submodule.span F2 (Set.range (fun a : {a : ℕ // a%r ≠ 0} => signature r e a.val))

theorem standard_span_eq_power_span {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hp : primitiveTwo r) (e : EmbeddingEnumeration r) :
    standardSignatureSpan r e = actualSignatureSpan r e := by
  let P := actualSignatureSpan r e
  have hone : (fun _ : Fin (half r) => (1:F2)) ∈ P := by
    rw [← last_signature hr hp e]
    exact Submodule.subset_span ⟨⟨half r,by omega⟩,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨k,hk,h | h⟩ := signed_representative hr hp a.val a.property
    · change signature r e a.val ∈ P
      have hv := circularValue_mod_eq hr h
      have he : signature r e a.val = signature r e (2^k) := by
        unfold signature; rw [hv]
      rw [he]
      exact Submodule.subset_span ⟨⟨k,by omega⟩,rfl⟩
    · change signature r e a.val ∈ P
      have hv := circularValue_mod_neg hr h
      have he : signature r e a.val = signature r e (2^k) + (fun _ => 1) := by
        funext j
        change negBit (e.embeddings j (circularValue r a.val)) =
          negBit (e.embeddings j (circularValue r (2^k))) + 1
        rw [hv, map_neg, negBit_neg]
        exact fun hz => circularValue_ne_zero hr (twoResidue_ne_zero hr k)
          ((e.embeddings j).injective (by simpa using hz))
      rw [he]
      exact P.add_mem (Submodule.subset_span ⟨⟨k,by omega⟩,rfl⟩) hone
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨⟨2^k.val,twoResidue_ne_zero hr k.val⟩,rfl⟩

end EvenFermat.Actual

#print axioms EvenFermat.Actual.residue_power_cover
#print axioms EvenFermat.Actual.standard_span_eq_power_span
