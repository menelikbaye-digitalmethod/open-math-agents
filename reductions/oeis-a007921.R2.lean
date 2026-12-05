import OMAStatements.S_oeis_a007921

/-!
# A007921: finite range verified, two tail steps left

The target says that a positive `k` is not a difference of two primes iff `k` is odd and
`k + 2` is composite.  For odd `k` this is elementary: if `p = q + k` is prime and `q` is an
odd prime, then `p` is even and bigger than two, so `q = 2` and `p = k + 2`.

The conjectural content is the even case (a weak form of de Polignac's conjecture).  This
reduction removes the finite range `k ≤ 1000` by explicit witnesses (`500` even numbers, one
prime pair each), and splits the remaining even ranges by divisibility by 3.  Both steps are
weak forms of de Polignac's conjecture; neither follows from a known theorem.
-/

namespace OMA.R_oeis_a007921_R2

open OMA.S_oeis_a007921

/-- Even differences above 1000 divisible by 3 are differences of two primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → Even k → 3 ∣ k → IsPrimeDiff k

/-- Even differences above 1000 not divisible by 3 are differences of two primes. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → Even k → ¬ 3 ∣ k → IsPrimeDiff k

/-- An odd positive difference of two primes has smaller prime 2. -/
lemma odd_gap (k : ℕ) (hk : Odd k) : IsPrimeDiff k ↔ (k + 2).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hq2 : q = 2 := by
      rcases hk with ⟨j, hj⟩
      have := hp.eq_two_or_odd
      have := hq.eq_two_or_odd
      have := hq.two_le
      omega
    simpa [hq2, Nat.add_comm] using hp
  · intro hp
    exact ⟨k + 2, 2, hp, Nat.prime_two, Nat.add_comm _ _⟩

/-- Every even `k ≤ 1000` is a difference of two primes, by explicit witnesses. -/
private lemma fin_even_half : ∀ t : ℕ, 1 ≤ t → t ≤ 500 → IsPrimeDiff (t + t) := by
  intro t h1 hk
  interval_cases t
  · exact ⟨5, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 13, by norm_num, by norm_num, by norm_num⟩

private lemma fin_even (k : ℕ) (h0 : 0 < k) (hk : k ≤ 1000) (he : Even k) : IsPrimeDiff k := by
  obtain ⟨t, rfl⟩ := he
  exact fin_even_half t (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007921.main := by
  intro h1 h2 k hk
  rcases k.even_or_odd with he | ho
  · have hd : IsPrimeDiff k := by
      by_cases hsmall : k ≤ 1000
      · exact fin_even k (by omega) hsmall he
      · by_cases h3 : 3 ∣ k
        · exact h1 k (by omega) he h3
        · exact h2 k (by omega) he h3
    constructor
    · intro h
      exact absurd hd h
    · intro h
      exact absurd h.1 (Nat.not_odd_iff_even.mpr he)
  · constructor
    · intro h
      exact ⟨ho, fun hp => h ((odd_gap k ho).mpr hp)⟩
    · intro h hgap
      exact h.2 ((odd_gap k ho).mp hgap)

end OMA.R_oeis_a007921_R2
