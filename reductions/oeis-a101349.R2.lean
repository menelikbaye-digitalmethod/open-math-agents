import OMAStatements.S_oeis_a101349

-- Reduction oeis-a101349.R2 of oeis-a101349.
-- Credit: @hafidh561
-- The target says a n ≤ 1 for every n ≥ 1.  Two distinct cubes k^3 < l^3 between the
-- consecutive primes prime n and prime (n+1) force k^3 < (k+1)^3 ≤ l^3, hence a prime gap
-- containing the whole cube interval (k^3, (k+1)^3).
-- H1 isolates the finite range prime (n+1) < 300^3: there the offending k needs k^3 < 300^3,
-- so k < 300, and for each 1 ≤ k < 300 we exhibit an explicit prime strictly between k^3 and
-- (k+1)^3 (a finite certificate checked by norm_num below).  This proves H1 completely.
-- H2 is the remaining tail prime (n+1) ≥ 27000000.
-- The reduction is genuine: H1 (the finite part) is proved in this file from the explicit
-- witnesses; only H2 remains as a hypothesis.

namespace OMA.R_oeis_a101349_R2
open OMA.S_oeis_a101349

/-- Finite part: no two cubes in a prime gap whose upper end is below `300 ^ 3`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → prime (n + 1) < 27000000 → a n ≤ 1

/-- Tail: the statement for indices whose next prime is at least `300 ^ 3`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 27000000 ≤ prime (n + 1) → a n ≤ 1

lemma no_prime_between (n : ℕ) (hn : 1 ≤ n) {r : ℕ} (hr : Nat.Prime r)
    (h1 : prime n < r) (h2 : r < prime (n + 1)) : False := by
  have h1' : Nat.nth Nat.Prime (n - 1) < r := h1
  have hp2 : prime (n + 1) = Nat.nth Nat.Prime n := by
    simp [prime]
  have hrj : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  rw [hp2, ← hrj] at h2
  rw [← hrj] at h1'
  have i1 : n - 1 < Nat.count Nat.Prime r := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h1'
  have i2 : Nat.count Nat.Prime r < n := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h2
  omega

lemma key (n m : ℕ) (hm : 1 ≤ n)
    (hint : ∀ k, 1 ≤ k → k < m → ∃ r : ℕ, Nat.Prime r ∧ k^3 < r ∧ r < (k+1)^3)
    (hbound : prime (n + 1) < m^3) : a n ≤ 1 := by
  classical
  set S : Set ℕ := {k : ℕ | prime n < k^3 ∧ k^3 < prime (n+1)} with hS
  have hfin : S.Finite := by
    apply Set.Finite.subset (Set.finite_Iio (prime (n+1) + 1))
    intro x hx
    have hx2 : x^3 < prime (n+1) := hx.2
    have hxle : x ≤ x^3 := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp
      · exact Nat.le_self_pow (by norm_num) x
    exact Nat.lt_succ_of_lt (lt_of_le_of_lt hxle hx2)
  show S.ncard ≤ 1
  rw [Set.ncard_le_one hfin]
  intro x hx y hy
  by_contra hne
  have hx1 : prime n < x^3 := hx.1
  have hx2 : x^3 < prime (n+1) := hx.2
  have hy2 : y^3 < prime (n+1) := hy.2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hxm : x < m := by
      by_contra h; push Not at h
      have : m^3 ≤ x^3 := Nat.pow_le_pow_left h 3
      omega
    have hxpos : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx1
      · exact h
    obtain ⟨r, hr, hr1, hr2⟩ := hint x hxpos hxm
    have hxy : (x+1)^3 ≤ y^3 := Nat.pow_le_pow_left (by omega) 3
    exact no_prime_between n hm hr (lt_trans hx1 hr1) (lt_trans (lt_of_lt_of_le hr2 hxy) hy2)
  · have hym : y < m := by
      by_contra h; push Not at h
      have : m^3 ≤ y^3 := Nat.pow_le_pow_left h 3
      omega
    have hypos : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · have hy1 : prime n < y^3 := hy.1
        subst h; simp at hy1
      · exact h
    obtain ⟨r, hr, hr1, hr2⟩ := hint y hypos hym
    have hyx : (y+1)^3 ≤ x^3 := Nat.pow_le_pow_left (by omega) 3
    exact no_prime_between n hm hr (lt_trans (hy.1) hr1) (lt_trans (lt_of_lt_of_le hr2 hyx) hx2)


theorem h1_proof : H1 := by
  intro n hn hb
  apply key n 300 hn _ hb
  intro k hk1 hkm
  interval_cases k
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10651, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19687, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21961, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24391, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32771, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42899, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50671, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68927, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨91127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103837, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨117659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨125003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨132661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨140611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨148891, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨166393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨185221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨195121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨205391, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨216023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨226991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨238331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨250049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨262147, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨274627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨287501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨300779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨314441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨328511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨343019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨357913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨405227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421891, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨438979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨456539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨474557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨493043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨512009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨531457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨551381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨592723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨614129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨636059, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨658507, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨681481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨704983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨729019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨753583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨778693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨804367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨830587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857407, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨884743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨912727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨970303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1000003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1030307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1092731, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1124867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1157627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1191019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1225061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259737, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1295033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1331023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1404937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1442899, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1520879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1560901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1643039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1685171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1728017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1771607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1815859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1860869, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1906627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1953151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2000381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2048413, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2097169, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2146691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2197021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2248117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2300003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2352641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2406121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2460397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2515477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2571409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2628077, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2685629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2744003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2803253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2863291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2924209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2985991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3048629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3112141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3176533, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3241801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3307973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3375007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3442963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3511817, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3581579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3652279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3723893, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3796451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3869917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3944329, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4019689, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4096013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4173287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4251553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4330757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4410947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4492157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4574299, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4657493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4741643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4826813, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4913009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5000213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5088467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5177719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5268031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5359379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5451779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5545273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5639759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5735357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5832007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5929747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6028571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6128491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6229507, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6331669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6434861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6539209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6644681, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6751271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6859003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6967897, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7077893, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7189081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7301389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7414879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7529573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7645387, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7762397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7880627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8000009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8120617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8242411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8365447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8489729, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8615137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8741839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8869747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8998919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9129331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9261013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9393949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9528131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9663629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9800363, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9938377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10077721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10218323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10360241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10503461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10648021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10793941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10941059, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11089577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11239427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11390641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11543227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11697097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11852359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12008999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12167009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12326393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12487177, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12649349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12812963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12977879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13144259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13312067, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13481287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13651943, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13824017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13997537, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14172493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14348909, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14526793, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14706127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14886943, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15069233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15253009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15438251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15625007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15813257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16003021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16194287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16387081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16581391, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16777259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16974611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17173523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17373989, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17576017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17779613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17984749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18191449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18399749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18609637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18821111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19034173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19248847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19465129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19683007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19902517, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20123659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20346427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20570839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20796901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21024581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21253937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21484973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21717643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21952003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22188053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22425779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22665191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22906307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23149153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23393659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23639923, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23887933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24137573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24389003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24642173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24897097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25153763, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25412201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25672379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25934341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26198083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26463607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26730901, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101349.main := by
  intro h1 h2 n hn
  by_cases h : prime (n + 1) < 27000000
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_oeis_a101349_R2
