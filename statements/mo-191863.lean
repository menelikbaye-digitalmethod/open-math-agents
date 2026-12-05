import Mathlib

/-!
# Showing that a crypto hash function is not permutation, possibly conditionally?

Source: https://mathoverflow.net/questions/191863
Credit: @tempico

joro (MathOverflow 191863): let f be a crypto hash function, say MD5 with output
n bits, restricted to n-bit inputs.  A cryptographer told him it is an open problem
whether such a restricted collision exists, i.e. f(x) = f(y) with x distinct from y;
collisions are widely believed to exist since permutations are a small fraction of
all functions.  He asks whether a collision can be shown for some popular hash
function, possibly conditionally; the proposed route via the Jacobian conjecture
in finite fields is a question about proof methods, not an extra mathematical
hypothesis inside the claim.

This file fixes the concrete instance named in the source: f = MD5, n = 128
(MD5 outputs 128 bits, so the restricted input is also 128 bits).  `md5` below is
the full RFC 1321 MD5 on byte messages: message padding, per-block compression
with the standard round functions, rotation amounts, sine-derived constants and
word indices, and the little-endian 128-bit digest.  The definition agrees with
reference MD5 test vectors (empty message, one block, block-boundary lengths 56
and 64, multi-block messages, and the 16-byte path used here).  A 128-bit input is read as its 16 bytes by a fixed bijection; the exact byte
order of this reading is immaterial to the claim, since any fixed reordering
of the 16 input bytes (and of the digest bytes) is a bijection, so collision
existence is invariant under it.
of a collision is invariant under it.

The statement is the restricted collision of the source: there exist two distinct
128-bit strings with equal MD5 digests, i.e. MD5 restricted to 128-bit inputs is
not injective, which for a self-map of a finite set of the same cardinality means
exactly that it is not a permutation.  The proof stays open, as the problem is
open.
-/

namespace OMA.S_mo_191863

/-- MD5 state: four 32-bit words. -/
abbrev State := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- The 64 additive constants of RFC 1321: floor of 2^32 times the absolute value
of the sine of i, for i = 1, ..., 64. -/
def K : List (BitVec 32) := [0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501, 0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821, 0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8, 0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a, 0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70, 0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665, 0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1, 0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

/-- Per-step left-rotation amounts of RFC 1321. -/
def S : List Nat := [7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21]

/-- The four auxiliary functions of RFC 1321, selected by step index i = 0, ..., 63. -/
def roundF (i : Nat) (b c d : BitVec 32) : BitVec 32 :=
  if i < 16 then (b &&& c) ||| (~~~b &&& d)
  else if i < 32 then (d &&& b) ||| (~~~d &&& c)
  else if i < 48 then b ^^^ c ^^^ d
  else c ^^^ (~~~d ||| b)

/-- The message-word index used at step i of the compression of one RFC 1321 block. -/
def msgIdx (i : Nat) : Nat :=
  if i < 16 then i
  else if i < 32 then (1 + 5 * i) % 16
  else if i < 48 then (5 + 3 * i) % 16
  else (7 * i) % 16

/-- One step of the RFC 1321 compression: rotate the mixed sum and add it into b. -/
def md5Step (m : List (BitVec 32)) (st : State) (i : Nat) : State :=
  match st with
  | (a, b, c, d) =>
    let t := a + roundF i b c d + (K.getD i 0) + (m.getD (msgIdx i) 0)
    (d, b + t.rotateLeft (S.getD i 0), b, c)

/-- The little-endian 32-bit word formed by four bytes. -/
def wordLE (bs : List (BitVec 8)) : BitVec 32 :=
  BitVec.ofNat 32 ((bs.getD 0 0).toNat + 256 * (bs.getD 1 0).toNat
    + 65536 * (bs.getD 2 0).toNat + 16777216 * (bs.getD 3 0).toNat)

/-- RFC 1321 compression of one 64-byte block, added into the running state. -/
def md5Block (st : State) (blk : List (BitVec 8)) : State :=
  let m : List (BitVec 32) :=
    (List.range 16).map (fun j =>
      wordLE [blk.getD (4 * j) 0, blk.getD (4 * j + 1) 0,
              blk.getD (4 * j + 2) 0, blk.getD (4 * j + 3) 0])
  let st2 := (List.range 64).foldl (fun st' i => md5Step m st' i) st
  match st, st2 with
  | (a, b, c, d), (a', b', c', d') => (a + a', b + b', c + c', d + d')

/-- Iterated RFC 1321 compression over all 64-byte blocks of a byte message. -/
def md5Blocks (st : State) (blks : List (BitVec 8)) : State :=
  (List.range ((blks.length + 63) / 64)).foldl
    (fun st' k => md5Block st' ((blks.drop (64 * k)).take 64)) st

/-- RFC 1321 padding: byte 128, then zero bytes up to length 56 modulo 64,
then the bit length of the message as 8 little-endian bytes. -/
def padMessage (msg : List (BitVec 8)) : List (BitVec 8) :=
  let l := msg.length
  let z := (120 - ((l + 1) % 64)) % 64
  let lenBytes := (List.range 8).map (fun i => BitVec.ofNat 8 (((l * 8) / (256 ^ i)) % 256))
  msg ++ [BitVec.ofNat 8 128] ++ (List.replicate z (BitVec.ofNat 8 0)) ++ lenBytes

/-- The four bytes of a 32-bit word in little-endian order. -/
def wordToBytes (w : BitVec 32) : List (BitVec 8) :=
  (List.range 4).map (fun i => BitVec.ofNat 8 ((w.toNat / (256 ^ i)) % 256))

/-- The 16 MD5 digest bytes of a byte message: the final state words a, b, c, d
in little-endian order. -/
def md5DigestBytes (msg : List (BitVec 8)) : List (BitVec 8) :=
  let st := md5Blocks (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476) (padMessage msg)
  match st with
  | (a, b, c, d) => wordToBytes a ++ wordToBytes b ++ wordToBytes c ++ wordToBytes d

/-- The 16 bytes of a 128-bit string, little-endian (the MD5 message for a
restricted input). -/
def bytesOfBV (x : BitVec 128) : List (BitVec 8) :=
  (List.range 16).map (fun i => BitVec.ofNat 8 ((x.toNat / (256 ^ i)) % 256))

/-- The 128-bit value whose big-endian byte representation is the given list
(digest assembly; the list has 16 bytes). -/
def bytesToBV (bs : List (BitVec 8)) : BitVec 128 :=
  BitVec.ofNat 128 (bs.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- MD5 (RFC 1321) restricted to n = 128-bit inputs, as a map on 128-bit strings:
the 128-bit input is read as its 16 bytes little-endian and hashed. -/
def md5 (x : BitVec 128) : BitVec 128 :=
  bytesToBV (md5DigestBytes (bytesOfBV x))

/-- The open problem of MathOverflow 191863 for the instance it names (MD5, n = 128
bits, input restricted to n bits): the restricted function admits a collision,
f(x) = f(y) with x not equal to y, i.e. it is not a permutation.  Widely believed
to be true; left unproved here as the problem is open. -/
theorem main : ∃ x y : BitVec 128, (md5 x = md5 y) ∧ x ≠ y := by
  sorry

end OMA.S_mo_191863
