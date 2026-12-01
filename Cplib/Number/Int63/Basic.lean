/-!
# Number.Int63.Basic

An allocation-free signed integer for the range normally needed in competitive
programming. Values use a 63-bit two's-complement representation stored in a
small `Nat`; arithmetic wraps modulo `2^63`.

Unlike `Int`, an `Int63` never grows into a big integer. In particular, every
value produced through the public API has an immediate `Nat` representation on
a 64-bit Lean runtime.
-/

namespace Cplib

/-- A wrapping signed 63-bit integer with range `[-2^62, 2^62 - 1]`.

The constructor is private so that the internal `Nat` remains at most
`2^63 - 1`. There is intentionally no proof field: this type is intended for
the executable part of competitive-programming submissions.
-/
structure Int63 where
  private mk ::
  val : Nat
deriving BEq, DecidableEq, Hashable

namespace Int63

instance : Inhabited Int63 := ⟨⟨0⟩⟩

/-- Largest raw representation, equal to `2^63 - 1`. -/
@[noinline] def maxRaw : Nat := 9223372036854775807

/-- Sign bit, equal to `2^62`. -/
@[noinline] def signBit : Nat := 4611686018427387904

/-- Base used by the allocation-free multiplication implementation. -/
private def limbBase : Nat := 2147483648

/-- Expose the unsigned 63-bit two's-complement representation. -/
@[inline] def toRaw (a : Int63) : Nat := a.val

/-- Construct a value from a raw representation.

Values above 63 bits are reduced modulo `2^63`. This slow normalization is
only needed at an API boundary; arithmetic operations avoid it.
-/
def ofRaw (n : Nat) : Int63 :=
  if n ≤ maxRaw then ⟨n⟩ else ⟨n % (maxRaw + 1)⟩

/-- Convert a natural number, wrapping modulo `2^63`. -/
@[inline] def ofNat (n : Nat) : Int63 := ofRaw n

/-- Whether the represented signed value is negative. -/
@[inline] def isNeg (a : Int63) : Bool := signBit ≤ a.val

/-- Absolute value as a `Nat`. The result is at most `2^62`. -/
@[inline] def natAbs (a : Int63) : Nat :=
  if a.isNeg then maxRaw - a.val + 1 else a.val

/-- Construct from a magnitude and sign, wrapping when positive `2^62` is
requested. -/
@[inline] private def ofSignMagnitude (negative : Bool) (magnitude : Nat) : Int63 :=
  if negative && magnitude != 0 then ⟨maxRaw - magnitude + 1⟩ else ⟨magnitude⟩

/-- Convert to the corresponding mathematical integer. -/
def toInt (a : Int63) : Int :=
  if a.isNeg then -(Int.ofNat a.natAbs) else Int.ofNat a.val

/-- Add modulo `2^63` without constructing `2^63` or a large intermediate. -/
@[inline] protected def add (a b : Int63) : Int63 :=
  let room := maxRaw - b.val
  if a.val ≤ room then ⟨a.val + b.val⟩ else ⟨a.val - room - 1⟩

/-- Subtract modulo `2^63`. -/
@[inline] protected def sub (a b : Int63) : Int63 :=
  if b.val ≤ a.val then ⟨a.val - b.val⟩
  else ⟨maxRaw - (b.val - a.val) + 1⟩

/-- Negate modulo `2^63`. In particular, negating the minimum value returns
the minimum value. -/
@[inline] protected def neg (a : Int63) : Int63 :=
  if a.val = 0 then a else ⟨maxRaw - a.val + 1⟩

/-- Convert an arbitrary-precision integer, wrapping modulo `2^63`. -/
def ofInt (a : Int) : Int63 :=
  match a with
  | .ofNat n => ofNat n
  | .negSucc n => Int63.neg (ofNat (n + 1))

/-- Multiply modulo `2^63` using 31-bit limbs.

Every individual `Nat` multiplication and addition stays within the immediate
range, avoiding accidental promotion to a big natural number.
-/
@[inline] protected def mul (a b : Int63) : Int63 :=
  let a0 := a.val % limbBase
  let a1 := a.val / limbBase
  let b0 := b.val % limbBase
  let b1 := b.val / limbBase
  let cross0 := (a0 * b1) % (limbBase * 2)
  let cross1 := (a1 * b0) % (limbBase * 2)
  let cross := cross0 + cross1
  let high := (cross % (limbBase * 2)) * limbBase
  let highHigh := (a1 % 2) * (b1 % 2) * signBit
  Int63.add (Int63.add ⟨a0 * b0⟩ ⟨high⟩) ⟨highHigh⟩

/-- Truncating division, rounding toward zero. Division by zero returns zero.
This matches `Int.tdiv` and the usual machine-integer convention. -/
@[inline] def tdiv (a b : Int63) : Int63 :=
  if b.val = 0 then ⟨0⟩
  else ofSignMagnitude (a.isNeg != b.isNeg) (a.natAbs / b.natAbs)

/-- Truncating remainder. Remainder by zero returns the dividend. -/
@[inline] def tmod (a b : Int63) : Int63 :=
  if b.val = 0 then a
  else ofSignMagnitude a.isNeg (a.natAbs % b.natAbs)

/-- Euclidean division, matching the `/` operation on Lean's `Int`.
Division by zero returns zero. -/
def ediv (a b : Int63) : Int63 :=
  if b.val = 0 then ⟨0⟩
  else
    let q := a.tdiv b
    let r := a.tmod b
    if r.isNeg then
      if b.isNeg then Int63.add q ⟨1⟩ else Int63.sub q ⟨1⟩
    else q

/-- Euclidean modulus, matching the `%` operation on Lean's `Int`.
The result is nonnegative when the divisor is nonzero. -/
def emod (a b : Int63) : Int63 :=
  if b.val = 0 then a
  else
    let r := a.tmod b
    if r.isNeg then ⟨b.natAbs - r.natAbs⟩ else r

/-- Binary exponentiation with wrapping multiplication. -/
def pow (base : Int63) (exponent : Nat) : Int63 :=
  go base ⟨1⟩ exponent
where
  go (base acc : Int63) : Nat → Int63
    | 0 => acc
    | n + 1 =>
      go (Int63.mul base base)
        (if (n + 1) % 2 = 0 then acc else Int63.mul acc base) ((n + 1) / 2)
  termination_by n => n
  decreasing_by omega

/-- Signed comparison. -/
@[inline] protected def compare (a b : Int63) : Ordering :=
  if a.isNeg != b.isNeg then
    if a.isNeg then .lt else .gt
  else compare a.val b.val

@[inline] protected def lt (a b : Int63) : Bool := Int63.compare a b == .lt
@[inline] protected def le (a b : Int63) : Bool := Int63.compare a b != .gt

/-- Minimum representable value, `-2^62`. -/
def minValue : Int63 := ⟨signBit⟩

/-- Maximum representable value, `2^62 - 1`. -/
def maxValue : Int63 := ⟨signBit - 1⟩

/-- Absolute value in `Int63`. As with fixed-width machine integers,
`abs minValue = minValue`. -/
@[inline] protected def abs (a : Int63) : Int63 :=
  if a.isNeg then Int63.neg a else a

/-- Bitwise AND on the 63-bit two's-complement representation. -/
@[inline] protected def land (a b : Int63) : Int63 := ⟨a.val &&& b.val⟩

/-- Bitwise OR on the 63-bit two's-complement representation. -/
@[inline] protected def lor (a b : Int63) : Int63 := ⟨a.val ||| b.val⟩

/-- Bitwise XOR on the 63-bit two's-complement representation. -/
@[inline] protected def xor (a b : Int63) : Int63 := ⟨a.val ^^^ b.val⟩

/-- Bitwise complement within 63 bits. -/
@[inline] protected def complement (a : Int63) : Int63 := ⟨maxRaw - a.val⟩

/-- Wrapping left shift. Shifting by at least 63 bits returns zero. -/
@[inline] protected def shiftLeft (a : Int63) (n : Nat) : Int63 :=
  if n < 63 then Int63.mul a ⟨1 <<< n⟩ else ⟨0⟩

/-- Arithmetic right shift. Shifting by at least 63 bits returns `-1` for a
negative value and zero otherwise. -/
@[inline] protected def shiftRight (a : Int63) (n : Nat) : Int63 :=
  if n < 63 then
    let shifted := a.val >>> n
    if a.isNeg then ⟨shifted ||| (maxRaw - (maxRaw >>> n))⟩ else ⟨shifted⟩
  else if a.isNeg then ⟨maxRaw⟩ else ⟨0⟩

/-- Parse a decimal signed integer and wrap it modulo `2^63`. -/
def ofString? (s : String) : Option Int63 :=
  if s.startsWith "-" then
    (s.drop 1).toNat?.map fun n => Int63.neg (ofNat n)
  else if s.startsWith "+" then
    (s.drop 1).toNat?.map ofNat
  else
    s.toNat?.map ofNat

/-- Parse a decimal signed integer, panicking and returning zero on malformed
input. -/
def ofString! (s : String) : Int63 :=
  (ofString? s).getD (panic! s!"Int63.ofString!: invalid integer: {s}")

instance : ToString Int63 where
  toString a := if a.isNeg then "-" ++ toString a.natAbs else toString a.val

instance : Repr Int63 where
  reprPrec a _ := toString a

instance : Zero Int63 := ⟨⟨0⟩⟩
instance : One Int63 := ⟨⟨1⟩⟩
instance (n : Nat) : OfNat Int63 n := ⟨ofNat n⟩
instance : Add Int63 := ⟨Int63.add⟩
instance : Sub Int63 := ⟨Int63.sub⟩
instance : Neg Int63 := ⟨Int63.neg⟩
instance : Mul Int63 := ⟨Int63.mul⟩
instance : Div Int63 := ⟨ediv⟩
instance : Mod Int63 := ⟨emod⟩
instance : NatPow Int63 := ⟨pow⟩
instance : LT Int63 := ⟨fun a b => Int63.lt a b⟩
instance : LE Int63 := ⟨fun a b => Int63.le a b⟩
instance (a b : Int63) : Decidable (a < b) := inferInstanceAs (Decidable (Int63.lt a b))
instance (a b : Int63) : Decidable (a ≤ b) := inferInstanceAs (Decidable (Int63.le a b))
instance : Ord Int63 := ⟨Int63.compare⟩
instance : Min Int63 := minOfLe
instance : Max Int63 := maxOfLe
instance : AndOp Int63 := ⟨Int63.land⟩
instance : OrOp Int63 := ⟨Int63.lor⟩
instance : Xor Int63 := ⟨Int63.xor⟩
instance : Complement Int63 := ⟨Int63.complement⟩
instance : HShiftLeft Int63 Nat Int63 := ⟨Int63.shiftLeft⟩
instance : HShiftRight Int63 Nat Int63 := ⟨Int63.shiftRight⟩

instance : Coe Nat Int63 := ⟨ofNat⟩
instance : Coe Int Int63 := ⟨ofInt⟩
instance : Coe Int63 Int := ⟨toInt⟩

end Int63

end Cplib
