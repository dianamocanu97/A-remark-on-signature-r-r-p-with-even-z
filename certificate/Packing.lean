import Arithmetic
import BitModel

/-! Correctness of the block representation of the signature polynomial. -/

namespace EvenZ
open Polynomial EvenFermat
open scoped BigOperators

private def digit (n v : ℕ) : F2 := if n < v then 1 else 0

private noncomputable def stream (r n : ℕ) : ℕ → ℕ → BinPoly
  | 0, _ => 0
  | m+1, v =>
    let w := (2*v)%r
    C (digit n w + digit n v) + X * stream r n m w

private theorem insert_digit (n v w b p : ℕ) :
    decode (if (decide (v > n) != decide (w > n)) then b ^^^ (1 <<< p) else b) =
      decode b + C (digit n w + digit n v) * X^p := by
  by_cases h : n < v <;> by_cases k : n < w <;>
    simp [h, k, digit, decode_xor, decode_shiftLeft, CharTwo.add_self_eq_zero]

private theorem pack_correct (r n m v p b o a : ℕ) :
    decode (packSignature r n m v p b o a) =
      decode a + decode b * X^o + X^(o+p) * stream r n m v := by
  induction m generalizing v p b o a with
  | zero => simp [packSignature, stream, decode_xor, decode_shiftLeft]
  | succ m ih =>
    rw [packSignature]
    split
    next he =>
      have h : p = 29 := by simpa using he
      subst p
      rw [ih, decode_xor, decode_shiftLeft, insert_digit]
      simp only [decode_zero, zero_mul, add_zero, Nat.add_zero, stream]
      rw [show o + 30 = (o+29)+1 by omega]
      simp only [pow_succ, pow_add]
      ring
    next =>
      rw [ih, insert_digit]
      simp only [stream, Nat.add_succ, pow_succ, pow_add]
      ring

private theorem stream_segment (r l j : ℕ) :
    edgePoly (threshold r) j +
       X^j * stream r (half r) l ((2^j)%r) =
    edgePoly (threshold r) (j+l) := by
  induction l generalizing j with
  | zero => simp [stream]
  | succ l ih =>
    have hnext : 2*(2^j %r)%r = 2^(j+1)%r := by
      rw [Nat.mul_mod_mod, pow_succ, Nat.mul_comm]
    have hpre : edgePoly (threshold r) (j+1) =
        edgePoly (threshold r) j + C (threshold r (j+1) + threshold r j) * X^j := by
      simp [edgePoly, Finset.sum_range_succ]
    rw [show j+(l+1) = (j+1)+l by omega, ← ih (j+1), hpre, stream, hnext]
    change edgePoly (threshold r) j +
      X^j * (C (threshold r (j+1) + threshold r j) +
        X * stream r (half r) l (2^(j+1) % r)) = _
    rw [pow_succ X]
    ring

theorem decode_signature {r : ℕ} (hr : 5 ≤ r) :
    decode (signature r) = signaturePolynomial r := by
  have hs := stream_segment r (half r) 0
  have hm : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
  simpa [signature, signaturePolynomial, pack_correct, half, edgePoly, hm] using hs

end EvenZ

namespace EvenZ
open Polynomial EvenFermat

/-- Every successful gcd result has exactly the manuscript's coprimality meaning. -/
theorem testGcd_correct {r g : ℕ} (hr : 5 ≤ r) (h : testGcd r = some g) :
    g = 1 ↔ gcdTest r := by
  have hn : half r ≠ 0 := by unfold half; omega
  have hs := polynomialGcd_one_iff ((1 <<< half r) + 1) (signature r) g h
  rw [decode_modulus _ hn, decode_signature hr, isCoprime_comm] at hs
  exact hs

end EvenZ
