import EnumerationSpec
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement

/-! The arithmetic filters in terms of mathlib's primality and multiplicative order. -/
namespace EvenZ

theorem primeTest_iff_prime (r : ℕ) : primeTest r = true ↔ r.Prime := by
  rw [primeTest_spec, Nat.prime_def_le_sqrt]
  simp only [Nat.le_sqrt]

theorem primitiveTwoTest_iff_orderOf (r : ℕ) (hr : 2 ≤ r) :
    primitiveTwoTest r = true ↔ orderOf (2 : ZMod r) = r - 1 := by
  haveI : NeZero r := ⟨by omega⟩
  haveI : Fact (1 < r) := ⟨by omega⟩
  have translate (k : ℕ) : (2^k)%r = 1 ↔ (2 : ZMod r)^k = 1 := by
    rw [← (ZMod.val_injective r).eq_iff, ZMod.val_one]
    have hcast : (2 : ZMod r)^k = ((2^k : ℕ) : ZMod r) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast]
  rw [primitiveTwoTest_spec r hr]
  simp only [translate]
  constructor
  · rintro ⟨hret, hmin⟩
    have hd := orderOf_dvd_of_pow_eq_one hret
    have htarget : 0 < r - 1 := by omega
    have hlo : 0 < orderOf (2 : ZMod r) := Nat.pos_of_dvd_of_pos hd htarget
    have hhi := Nat.le_of_dvd htarget hd
    by_contra hne
    exact hmin _ hlo (by omega) ((translate _).mpr (pow_orderOf_eq_one _))
  · intro ho
    refine ⟨?_, fun m hm hlt hp => ?_⟩
    · rw [← ho]; exact pow_orderOf_eq_one _
    · have hd := orderOf_dvd_of_pow_eq_one ((translate _).mp hp)
      rw [ho] at hd
      have := Nat.le_of_dvd hm hd
      omega

/-- The accepted list represents exactly 3,160 distinct conductors. -/
theorem accepted_card : (scan 100000).accepted.toFinset.card = 3160 := by
  rw [List.toFinset_card_of_nodup (scan_nodup 100000)]
  exact census_facts.2.2.2.2.2.2.1

#print axioms accepted_card
#print axioms primeTest_iff_prime
#print axioms primitiveTwoTest_iff_orderOf

end EvenZ
