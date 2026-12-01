import Enumeration

/-! Kernel proofs for the finite algorithm. -/
namespace EvenZ

theorem trial_spec (r d fuel : Nat) :
    trial r fuel d = true ↔
      ∀ m, d ≤ m → m < d + fuel → m*m ≤ r → r%m ≠ 0 := by
  induction fuel generalizing d with
  | zero => simp only [trial, true_iff, Nat.add_zero]; intro m hlo hhi; omega
  | succ fuel ih =>
    by_cases large : r < d*d
    · simp only [trial, if_pos large, true_iff]
      intro m hdm _ hsq
      have := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hit : r%d = 0
      · simp only [trial, if_neg large, hit, beq_self_eq_true, if_true, Bool.false_eq_true,
          false_iff]
        intro h
        exact h d (by omega) (by omega) (by omega) hit
      · simp only [trial, if_neg large, beq_iff_eq, hit, if_false, ih]
        constructor
        · intro h m hdm hlim hsq
          by_cases hm : m=d
          · simpa [hm] using hit
          · exact h m (by omega) (by omega) hsq
        · intro h m hdm hlim hsq
          exact h m (by omega) (by omega) hsq

theorem primeTest_spec (r : Nat) :
    primeTest r = true ↔ 2 ≤ r ∧ ∀ m, 2 ≤ m → m*m ≤ r → ¬m ∣ r := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr, fun m hm hsq hd => ?_⟩
    have mm : m ≤ m*m := by
      have he := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
      simpa using he
    exact h m hm (by omega) hsq (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hr,h⟩
    exact ⟨hr, fun m hm _ hsq hz => h m hm hsq (Nat.dvd_of_mod_eq_zero hz)⟩

theorem firstReturn_spec (r fuel e : Nat) :
    firstReturnAtEnd r fuel ((2^e)%r) = true ↔
    0 < fuel ∧ (2^(e+fuel))%r = 1 ∧
      ∀ m, e < m → m < e+fuel → (2^m)%r ≠ 1 := by
  induction fuel generalizing e with
  | zero => simp [firstReturnAtEnd]
  | succ fuel ih =>
    have next : (2 * ((2^e)%r))%r = (2^(e+1))%r := by
      rw [Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm]
    rw [firstReturnAtEnd, next]
    by_cases h : (2^(e+1))%r = 1
    · simp only [h, beq_self_eq_true, if_true, beq_iff_eq, Nat.zero_lt_succ, true_and]
      constructor
      · rintro rfl
        exact ⟨by simpa using h, fun m h1 h2 => by omega⟩
      · intro hh
        by_cases hz : fuel=0
        · exact hz
        · exact False.elim (hh.2 (e+1) (by omega) (by omega) h)
    · simp only [beq_iff_eq, h, if_false, ih, Nat.zero_lt_succ, true_and]
      have sumEq : e + fuel.succ = (e+1)+fuel := by omega
      rw [sumEq]
      constructor
      · rintro ⟨_, hret, hearlt⟩
        refine ⟨hret, fun m hem hlim => ?_⟩
        by_cases hm : m=e+1
        · simpa [hm] using h
        · exact hearlt m (by omega) hlim
      · rintro ⟨hret, hearlt⟩
        refine ⟨?_, hret, fun m he hlim => hearlt m (by omega) hlim⟩
        by_cases hf : fuel=0
        · simp only [hf, Nat.add_zero] at hret
          contradiction
        · omega

theorem primitiveTwoTest_spec (r : Nat) (hr : 2 ≤ r) :
    primitiveTwoTest r = true ↔
      (2^(r-1))%r = 1 ∧ ∀ m, 0 < m → m < r-1 → (2^m)%r ≠ 1 := by
  have h := firstReturn_spec r (r-1) 0
  simpa [primitiveTwoTest, Nat.mod_eq_of_lt (show 1<r by omega), show 0 < r-1 by omega]
    using h

/-- The three arithmetic filters and the binary gcd test, as explicit propositions. -/
def qualifies (r : Nat) : Prop :=
  primeTest r = true ∧ (r%8 = 3 ∨ r%8 = 5) ∧
  primitiveTwoTest r = true ∧ testGcd r = some 1

theorem mem_visit (s : Census) (r x : Nat) :
    x ∈ (visit s r).accepted ↔ x ∈ s.accepted ∨ (x=r ∧ qualifies r) := by
  have hqual : qualifies r ↔ primeTest r = true ∧ (r%8 == 3 || r%8 == 5) = true ∧
      primitiveTwoTest r = true ∧ testGcd r = some 1 := by simp [qualifies]
  cases hp : primeTest r <;> cases hc : (r%8 == 3 || r%8 == 5) <;>
    cases ho : primitiveTwoTest r <;> cases hg : testGcd r with
    | none => simp [visit, hqual, hp, hc, ho, hg]
    | some v =>
      rcases v with _|_|v <;>
        simp [visit, hqual, hp, hc, ho, hg, or_comm]

theorem mem_scanAux (fuel start x : Nat) (s : Census) :
    x ∈ (scanAux fuel start s).accepted ↔
      x ∈ s.accepted ∨ (start ≤ x ∧ x < start+fuel ∧ qualifies x) := by
  induction fuel generalizing start s with
  | zero => simp [scanAux]; omega
  | succ fuel ih =>
    rw [scanAux, ih, mem_visit]
    constructor
    · rintro ((hs|⟨rfl,hq⟩)|⟨hlo,hhi,hq⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨by omega, by omega,hq⟩
      · exact Or.inr ⟨by omega, by omega,hq⟩
    · rintro (hs|⟨hlo,hhi,hq⟩)
      · exact Or.inl (Or.inl hs)
      · by_cases heq : x=start
        · subst start; exact Or.inl (Or.inr ⟨rfl,hq⟩)
        · exact Or.inr ⟨by omega,by omega,hq⟩

theorem mem_scan (upper x : Nat) :
    x ∈ (scan upper).accepted ↔ 5 ≤ x ∧ x ≤ upper ∧ qualifies x := by
  simp only [scan, mem_scanAux, List.not_mem_nil, false_or]
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha, by omega, hc⟩

theorem visit_nodup (s : Census) (r : Nat) (hd : s.accepted.Nodup)
    (hn : r ∉ s.accepted) : (visit s r).accepted.Nodup := by
  cases hp : primeTest r <;> cases hc : (r%8 == 3 || r%8 == 5) <;>
    cases ho : primitiveTwoTest r <;> cases hg : testGcd r with
    | none => simp [visit, hp, hc, ho, hg, hd]
    | some v => rcases v with _|_|v <;> simp [visit, hp, hc, ho, hg, hd, hn]

theorem scanAux_nodup (fuel start : Nat) (s : Census) (hd : s.accepted.Nodup)
    (hb : ∀ x ∈ s.accepted, x < start) : (scanAux fuel start s).accepted.Nodup := by
  induction fuel generalizing s start with
  | zero => exact List.pairwise_reverse.mpr (hd.imp (fun h => Ne.symm h))
  | succ fuel ih =>
    rw [scanAux]
    apply ih
    · exact visit_nodup s start hd (fun h => Nat.lt_irrefl _ (hb _ h))
    · intro x hx
      rcases (mem_visit s start x).mp hx with hs | ⟨rfl,_⟩
      · have := hb _ hs; omega
      · omega

theorem scan_nodup (upper : Nat) : (scan upper).accepted.Nodup := by
  apply scanAux_nodup
  · exact List.nodup_nil
  · simp

/-- Every visit can only increase the number of failed gcd computations. -/
theorem visit_exhausted_ge (s : Census) (r : Nat) :
    s.exhausted ≤ (visit s r).exhausted := by
  cases hp : primeTest r <;> cases hc : (r%8 == 3 || r%8 == 5) <;>
    cases ho : primitiveTwoTest r <;> cases hg : testGcd r with
    | none => simp [visit, hp, hc, ho, hg]
    | some v => rcases v with _|_|v <;> simp [visit, hp, hc, ho, hg]

theorem scanAux_exhausted_ge (fuel start : Nat) (s : Census) :
    s.exhausted ≤ (scanAux fuel start s).exhausted := by
  induction fuel generalizing start s with
  | zero => exact Nat.le_refl _
  | succ fuel ih => exact Nat.le_trans (visit_exhausted_ge s start) (ih _ _)

theorem exhausted_of_none (fuel start r : Nat) (s : Census)
    (lo : start ≤ r) (hi : r < start+fuel)
    (hp : primeTest r = true) (hc : r%8 = 3 ∨ r%8 = 5)
    (ho : primitiveTwoTest r = true) (hn : testGcd r = none) :
    0 < (scanAux fuel start s).exhausted := by
  induction fuel generalizing start s with
  | zero => omega
  | succ fuel ih =>
    rw [scanAux]
    by_cases heq : start = r
    · subst start
      have hcb : (r%8 == 3 || r%8 == 5) = true := by simpa using hc
      have grow : (visit s r).exhausted = s.exhausted + 1 := by
        simp [visit, hp, hcb, ho, hn]
      have upper := scanAux_exhausted_ge fuel (r+1) (visit s r)
      omega
    · exact ih (start+1) (visit s start) (by omega) (by omega)

/-- A zero exhaustion counter gives totality for every input reaching the gcd test. -/
theorem testGcd_defined_of_zero (upper r : Nat)
    (hz : (scan upper).exhausted = 0) (lo : 5 ≤ r) (hi : r ≤ upper)
    (hp : primeTest r = true) (hc : r%8 = 3 ∨ r%8 = 5)
    (ho : primitiveTwoTest r = true) : ∃ g, testGcd r = some g := by
  cases hn : testGcd r with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have h := exhausted_of_none (upper-4) 5 r {} lo (by omega) hp hc ho hn
    change 0 < (scan upper).exhausted at h
    omega

theorem testGcd_defined (r : Nat) (lo : 5 ≤ r) (hi : r ≤ 100000)
    (hp : primeTest r = true) (hc : r%8 = 3 ∨ r%8 = 5)
    (ho : primitiveTwoTest r = true) : ∃ g, testGcd r = some g := by
  exact testGcd_defined_of_zero 100000 r census_facts.2.2.2.2.2.1 lo hi hp hc ho

#print axioms testGcd_defined
#print axioms scan_nodup
#print axioms primeTest_spec
#print axioms primitiveTwoTest_spec
#print axioms mem_scan
end EvenZ
