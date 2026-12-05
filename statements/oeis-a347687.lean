import Mathlib

/-!
# A347687: Triangle read by rows: T(n,k) (1<=k<=n) = (r(n+k)-r(k))/(2*n), where {r(i), i>=1} is the n-th row of array A347684.

Source: https://oeis.org/A347687
Credit: @kristianstoyl

Comment lines of A347687 (the entry is by N. J. A. Sloane, Sep 19 2021):
  Stated another way, T(n,k) = (1/(2*n)) * (A347684(n,k+n) - A347684(n,k)) for 1 <= k <= n.
  Conjecture: Row n is not just the rescaled differences between the first two blocks of n terms
  of row n of A347684, but is in fact the rescaled differences between any two successive blocks of
  n terms that start at positions == 1 (mod n). See also the comments in A347684.

Reading of the conjecture. Row n of A347684 is r(1), r(2), ...; its blocks of n terms starting at
positions == 1 (mod n) are (r(j*n+1), ..., r(j*n+n)) for j = 0, 1, 2, .... The claim is that for
every n >= 1, every j >= 0 and every 1 <= i <= n the rescaled difference of the blocks j+1 and j,
(r((j+1)*n+i) - r(j*n+i))/(2*n), equals T(n,i) (which is by definition the case j = 0).

Definitions, as in the entries (comments and Maple program of A347684 and A347687), and the same as
in the project's statement of A347684:
* u^(-1) mod v is the residue r in 0..v-1 with u*r == 1 (mod v); `invMod u v` is the least
  such r in 0..v-1 (it is unique when gcd(u,v) = 1, and it is 0 for v = 1, as in Maple).
* red_inv(u,v) is u^(-1) mod v if 2*(u^(-1) mod v) <= v, otherwise v - u^(-1) mod v.
* f(x,y) = x*red_inv(x,y) + y*red_inv(y,x) if gcd(x,y) = 1, and 0 otherwise; A347684(n,k) = f(n,k).
* T(n,k) = (A347684(n,n+k) - A347684(n,k))/(2*n) with integer (floor) division.

About the division and the row n = 1. For n >= 2 every difference r((j+1)*n+i) - r(j*n+i) is in
fact an exact multiple of 2*n; so that the integer division cannot hide anything, the statement
has a second part asserting, for n >= 2, the exact identity
r((j+1)*n+i) - r(j*n+i) = 2*n*T(n,i). The row n = 1 is degenerate in the entry itself: row 1 of
A347684 is 0, 1, 1, 1, ..., so the Maple program gives (r(2) - r(1))/2 = 1/2 for T(1,1), while the
DATA of A347687 lists T(1,1) = 0. Following the DATA, T(1,1) = 0 here (floor division), and for
n = 1 the claim is stated in the same floor-division form: floor((r(j+2) - r(j+1))/2) = 0 = T(1,1)
for all j. (With exact rational division the instance n = 1, j = 0 against j = 1 would read
1/2 = 0; this is an inconsistency of the entry at n = 1, not of the conjecture for n >= 2.)

Data check: with these definitions the rows n = 1..13 of T (91 terms) were evaluated and agree with
the DATA of A347687: [0], [1,0], [1,1,0], [1,0,1,0], [1,2,2,1,0], [1,0,0,0,1,0], [1,3,2,2,3,1,0],
..., [1,6,4,3,5,2,2,5,3,4,6,1,0].
-/

namespace OMA.S_oeis_a347687

/-- u^(-1) mod v: the least r in 0..v-1 with u*r == 1 (mod v), and 0 if there is none. -/
def invMod (u v : ℕ) : ℕ := ((List.range v).find? (fun r => u * r % v == 1 % v)).getD 0

/-- The reduced inverse red_inv(u,v) of u mod v. -/
def redInv (u v : ℕ) : ℕ := if v < 2 * invMod u v then v - invMod u v else invMod u v

/-- f(x,y) = x*red_inv(x,y) + y*red_inv(y,x) if gcd(x,y) = 1, and 0 otherwise. -/
def f (x y : ℕ) : ℕ := if Nat.gcd x y = 1 then x * redInv x y + y * redInv y x else 0

/-- A347684(n,k) = f(n,k), n, k >= 1; row n of the array is r(k) = A347684(n,k). -/
def A347684 (n k : ℕ) : ℕ := f n k

/-- A347687: T(n,k) = (A347684(n,n+k) - A347684(n,k))/(2n), 1 <= k <= n (integer division). -/
def T (n k : ℕ) : ℤ := ((A347684 n (n + k) : ℤ) - A347684 n k) / (2 * n)

/-- The conjecture: for n >= 1, j >= 0 and 1 <= i <= n, the rescaled difference between the
blocks j+1 and j of row n of A347684 at position i is T(n,i); for n >= 2 the difference is exactly
2*n*T(n,i). -/
theorem main : ∀ n j i : ℕ, 1 ≤ n → 1 ≤ i → i ≤ n →
    ((A347684 n ((j + 1) * n + i) : ℤ) - A347684 n (j * n + i)) / (2 * n) = T n i ∧
    (2 ≤ n → (A347684 n ((j + 1) * n + i) : ℤ) - A347684 n (j * n + i) = 2 * n * T n i) := by
  sorry

end OMA.S_oeis_a347687
