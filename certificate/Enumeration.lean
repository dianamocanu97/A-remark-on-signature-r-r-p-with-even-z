import Std

/-!
# Exhaustive finite certificate for the Freitas–Mocanu manuscript

All arithmetic uses unbounded natural numbers. A binary polynomial is encoded
as a natural number, with the coefficient of X^i in bit i. The code is total:
if the polynomial Euclidean algorithm exhausts its fuel, it reports failure;
the certificate explicitly checks that this never happens in the stated range.

The full result uses Lean's `native_decide`. Small examples at the end of this
file use kernel-checked simplification and the defining equations.
-/

namespace EvenZ

/-- Trial division by every integer d ≥ 2 with d² ≤ r. -/
def trial (r : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > r then true
    else if r % d == 0 then false
    else trial r fuel (d + 1)

def primeTest (r : Nat) : Bool := r ≥ 2 && trial r r 2

/-- Start at 1 and double modulo r. Check that the first return to 1
occurs on precisely the (r-1)-st step. -/
def firstReturnAtEnd (r : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | remaining + 1, v =>
    let w := (2 * v) % r
    if w == 1 then remaining == 0
    else firstReturnAtEnd r remaining w

def primitiveTwoTest (r : Nat) : Bool := firstReturnAtEnd r (r-1) 1

/-- Generate s_j=[v_j>n] XOR [v_(j+1)>n] in ascending exponent order.
Pack blocks of 30 before shifting into the accumulated polynomial. -/
def packSignature (r n : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, block, offset, acc => acc ^^^ (block <<< offset)
  | remaining + 1, v, position, block, offset, acc =>
    let w := (2 * v) % r
    let bit := decide (v > n) != decide (w > n)
    let nextBlock := if bit then block ^^^ (1 <<< position) else block
    if position == 29 then
      packSignature r n remaining w 0 0 (offset+30) (acc ^^^ (nextBlock <<< offset))
    else
      packSignature r n remaining w (position+1) nextBlock offset acc

def signature (r : Nat) : Nat :=
  let n := (r-1)/2
  packSignature r n n 1 0 0 0 0

/-- Cancel the larger leading monomial by XORing the other polynomial
shifted by the degree difference. Return none if the fuel was exhausted. -/
def cancel : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, a, b =>
    if a == 0 then some b
    else if b == 0 then some a
    else
      let i := a.log2
      let j := b.log2
      if j ≤ i then cancel fuel (a ^^^ (b <<< (i-j))) b
      else cancel fuel a (b ^^^ (a <<< (j-i)))

def polynomialGcd (a b : Nat) : Option Nat :=
  cancel (a.log2 + b.log2 + 3) a b

def testGcd (r : Nat) : Option Nat :=
  let n := (r-1)/2
  polynomialGcd ((1 <<< n) + 1) (signature r)

structure Census where
  primes : Nat := 0
  congruence : Nat := 0
  primitive : Nat := 0
  unitGcd : Nat := 0
  nonunitGcd : Nat := 0
  exhausted : Nat := 0
  accepted : List Nat := []
  deriving DecidableEq, Repr

def visit (s : Census) (r : Nat) : Census :=
  if !primeTest r then s
  else
    let s := {s with primes := s.primes+1}
    if !(r%8 == 3 || r%8 == 5) then s
    else
      let s := {s with congruence := s.congruence+1}
      if !primitiveTwoTest r then s
      else
        let s := {s with primitive := s.primitive+1}
        match testGcd r with
        | none => {s with exhausted := s.exhausted+1}
        | some 1 => {s with unitGcd := s.unitGcd+1, accepted := r :: s.accepted}
        | some _ => {s with nonunitGcd := s.nonunitGcd+1}

def scanAux : Nat → Nat → Census → Census
  | 0, _, s => {s with accepted := s.accepted.reverse}
  | remaining + 1, r, s => scanAux remaining (r+1) (visit s r)

/-- Visit each integer from 5 through upper, inclusive, exactly once. -/
def scan (upper : Nat) : Census := scanAux (upper-4) 5 {}

/-- Parse the bracketed data from the accompanying original repository file.
Every comma-separated field must be a natural number. A malformed file gives
none, which is distinct from every successful census. -/
private def parsePublished (s : String) : Option (List Nat) := do
  let [_,body] := s.splitOn "[" | none
  let [values,suffix] := body.splitOn "]" | none
  if !suffix.trim.isEmpty then none
  (values.splitOn ",").mapM (fun field => field.trim.toNat?)

def published : Option (List Nat) :=
  parsePublished (include_str "complete_set_r.txt")

/-- Nonsquarefree and nonunit-gcd regression at conductor 29. Binary 11
represents the polynomial X³+X+1. This example uses kernel reduction. -/
theorem example29 : primeTest 29 = true ∧ primitiveTwoTest 29 = true ∧
    testGcd 29 = some 11 := by
  simp +decide [primeTest, trial, primitiveTwoTest, firstReturnAtEnd, testGcd,
    polynomialGcd, signature, packSignature, cancel, Nat.log2]

theorem example5 : primeTest 5 = true ∧ primitiveTwoTest 5 = true ∧
    testGcd 5 = some 1 := by
  simp +decide [primeTest, trial, primitiveTwoTest, firstReturnAtEnd, testGcd,
    polynomialGcd, signature, packSignature, cancel, Nat.log2]

/-- One evaluation checks all counts and the entire ascending list. -/
def finiteCheck (upper : Nat) : Bool :=
  let s := scan upper
  s.primes == 9590 && s.congruence == 4807 && s.primitive == 3602 &&
    s.unitGcd == 3160 && s.nonunitGcd == 442 && s.exhausted == 0 &&
    s.accepted.length == 3160 && some s.accepted == published

/-- The reflected, exhaustive finite certificate. -/
theorem finiteCheck_100000 : finiteCheck 100000 = true := by native_decide

/-- Statement of the finite conclusions as ordinary equalities on the
computed census. The eighth conjunct is equality of every list entry,
including its order. -/
theorem census_facts :
    let s := scan 100000
    s.primes = 9590 ∧ s.congruence = 4807 ∧ s.primitive = 3602 ∧
    s.unitGcd = 3160 ∧ s.nonunitGcd = 442 ∧ s.exhausted = 0 ∧
    s.accepted.length = 3160 ∧ some s.accepted = published := by
  simpa only [finiteCheck, Bool.and_eq_true, beq_iff_eq, and_assoc]
    using finiteCheck_100000

#print axioms census_facts
#print axioms example5
#print axioms example29
#print axioms finiteCheck_100000

end EvenZ
