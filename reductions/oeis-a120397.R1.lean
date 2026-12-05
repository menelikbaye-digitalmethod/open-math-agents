import OMAStatements.S_oeis_a120397
-- Credit: @aniket-yamle
namespace OMA.R_oeis_a120397_R1



/-- A composite at most 4096 has a prime divisor at most 64. -/
private theorem trial_sound {n : ℕ} (hn : n ≤ 4096)
    (test : (decide (2 ≤ n) && ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all (fun t => decide (n=t ∨ n%t ≠ 0))) = true) : n.Prime := by
  obtain ⟨lo, ht⟩ := Bool.and_eq_true_iff.mp test
  have hlo : 2 ≤ n := of_decide_eq_true lo
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hle : n.minFac ≤ 64 := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show 65 ≤ n.minFac by omega) 2
    norm_num at this
    omega
  have listed : ∀ t : Fin 65, t.val.Prime → t.val ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) := by decide +kernel
  have prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have mem := listed ⟨n.minFac,by omega⟩ prime
  have hc := of_decide_eq_true (List.all_eq_true.mp ht _ mem)
  rcases hc with he|he
  · exact h (he.symm ▸ prime)
  · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Entry k stores a prime summand for the even gap 2*(start+k)+4. -/
private theorem block_sound {start : ℕ} {xs : List ℕ}
    (cert : (xs.zipIdx start).all (fun z =>
      let a := z.1
      let d := 2*z.2+4
      decide (a ≤ d ∧ d ≤ 4096) && (((fun n : ℕ => (decide (2 ≤ n) && ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all (fun t => decide (n=t ∨ n%t ≠ 0)))) a) && ((fun n : ℕ => (decide (2 ≤ n) && ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all (fun t => decide (n=t ∨ n%t ≠ 0)))) (d-a)))) = true)
    {i : ℕ} (hlo : start ≤ i) (hhi : i < start+xs.length) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  let k := i-start
  have hk : k < xs.length := by dsimp [k]; omega
  let a := xs[k]
  have hz : (a,i) ∈ xs.zipIdx start := by
    rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
    exact ⟨hlo, by simp [k, a, List.getElem?_eq_getElem hk]⟩
  have hc := List.all_eq_true.mp cert _ hz
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h2,h3⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hle,hbound⟩ := of_decide_eq_true h0
  exact ⟨a,hle,trial_sound (by omega) h2,trial_sound (by omega) h3⟩

private theorem block_0 {i : ℕ} (lo : 0 ≤ i) (hi : i < 64) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3]) (by decide +kernel) lo hi

private theorem block_64 {i : ℕ} (lo : 64 ≤ i) (hi : i < 128) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7]) (by decide +kernel) lo hi

private theorem block_128 {i : ℕ} (lo : 128 ≤ i) (hi : i < 192) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3]) (by decide +kernel) lo hi

private theorem block_192 {i : ℕ} (lo : 192 ≤ i) (hi : i < 256) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5]) (by decide +kernel) lo hi

private theorem block_256 {i : ℕ} (lo : 256 ≤ i) (hi : i < 320) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11]) (by decide +kernel) lo hi

private theorem block_320 {i : ℕ} (lo : 320 ≤ i) (hi : i < 384) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13]) (by decide +kernel) lo hi

private theorem block_384 {i : ℕ} (lo : 384 ≤ i) (hi : i < 448) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11]) (by decide +kernel) lo hi

private theorem block_448 {i : ℕ} (lo : 448 ≤ i) (hi : i < 512) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5]) (by decide +kernel) lo hi

private theorem block_512 {i : ℕ} (lo : 512 ≤ i) (hi : i < 576) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 3]) (by decide +kernel) lo hi

private theorem block_576 {i : ℕ} (lo : 576 ≤ i) (hi : i < 640) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3]) (by decide +kernel) lo hi

private theorem block_640 {i : ℕ} (lo : 640 ≤ i) (hi : i < 704) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 41, 11]) (by decide +kernel) lo hi

private theorem block_704 {i : ℕ} (lo : 704 ≤ i) (hi : i < 768) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 3, 5, 7, 43, 3, 5, 7]) (by decide +kernel) lo hi

private theorem block_768 {i : ℕ} (lo : 768 ≤ i) (hi : i < 832) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [17, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5, 7, 3]) (by decide +kernel) lo hi

private theorem block_832 {i : ℕ} (lo : 832 ≤ i) (hi : i < 896) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3, 3, 5]) (by decide +kernel) lo hi

private theorem block_896 {i : ℕ} (lo : 896 ≤ i) (hi : i < 960) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43]) (by decide +kernel) lo hi

private theorem block_960 {i : ℕ} (lo : 960 ≤ i) (hi : i < 1024) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11]) (by decide +kernel) lo hi

private theorem block_1024 {i : ℕ} (lo : 1024 ≤ i) (hi : i < 1088) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [13, 37, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 61, 11, 13, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17]) (by decide +kernel) lo hi

private theorem block_1088 {i : ℕ} (lo : 1088 ≤ i) (hi : i < 1152) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [19, 3, 5, 7, 47, 11, 13, 41, 17, 19, 47, 23, 43, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13]) (by decide +kernel) lo hi

private theorem block_1152 {i : ℕ} (lo : 1152 ≤ i) (hi : i < 1216) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11]) (by decide +kernel) lo hi

private theorem block_1216 {i : ℕ} (lo : 1216 ≤ i) (hi : i < 1280) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 3, 5, 7, 53, 11, 13, 41, 17, 19, 3, 5, 7, 53, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5]) (by decide +kernel) lo hi

private theorem block_1280 {i : ℕ} (lo : 1280 ≤ i) (hi : i < 1344) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 61, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 103, 11, 13, 31, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3]) (by decide +kernel) lo hi

private theorem block_1344 {i : ℕ} (lo : 1344 ≤ i) (hi : i < 1408) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17]) (by decide +kernel) lo hi

private theorem block_1408 {i : ℕ} (lo : 1408 ≤ i) (hi : i < 1472) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [17, 3, 5, 7, 31, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7]) (by decide +kernel) lo hi

private theorem block_1472 {i : ℕ} (lo : 1472 ≤ i) (hi : i < 1536) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [31, 11, 13, 37, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7]) (by decide +kernel) lo hi

private theorem block_1536 {i : ℕ} (lo : 1536 ≤ i) (hi : i < 1600) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [53, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 37, 17, 19, 31, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11]) (by decide +kernel) lo hi

private theorem block_1600 {i : ℕ} (lo : 1600 ≤ i) (hi : i < 1664) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [13, 3, 5, 7, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7]) (by decide +kernel) lo hi

private theorem block_1664 {i : ℕ} (lo : 1664 ≤ i) (hi : i < 1728) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 37, 17, 19, 43, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 67]) (by decide +kernel) lo hi

private theorem block_1728 {i : ℕ} (lo : 1728 ≤ i) (hi : i < 1792) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 59, 11, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3]) (by decide +kernel) lo hi

private theorem block_1792 {i : ℕ} (lo : 1792 ≤ i) (hi : i < 1856) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5]) (by decide +kernel) lo hi

private theorem block_1856 {i : ℕ} (lo : 1856 ≤ i) (hi : i < 1920) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 79, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19]) (by decide +kernel) lo hi

private theorem block_1920 {i : ℕ} (lo : 1920 ≤ i) (hi : i < 1984) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [11, 13, 79, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 37, 3]) (by decide +kernel) lo hi

private theorem block_1984 {i : ℕ} (lo : 1984 ≤ i) (hi : i < 2047) :
    ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  exact block_sound (xs := [5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 3]) (by decide +kernel) lo hi

private theorem certificate : ∀ i : ℕ, i < 2047 → ∃ a : ℕ, a ≤ 2*i+4 ∧ a.Prime ∧ (2*i+4-a).Prime := by
  intro i hi
  by_cases h2 : i < 1024
  ·
    by_cases h4 : i < 512
    ·
      by_cases h6 : i < 256
      ·
        by_cases h8 : i < 128
        ·
          by_cases h10 : i < 64
          ·
            exact block_0 (by omega) (by omega)
          ·
            exact block_64 (by omega) (by omega)
        ·
          by_cases h10 : i < 192
          ·
            exact block_128 (by omega) (by omega)
          ·
            exact block_192 (by omega) (by omega)
      ·
        by_cases h8 : i < 384
        ·
          by_cases h10 : i < 320
          ·
            exact block_256 (by omega) (by omega)
          ·
            exact block_320 (by omega) (by omega)
        ·
          by_cases h10 : i < 448
          ·
            exact block_384 (by omega) (by omega)
          ·
            exact block_448 (by omega) (by omega)
    ·
      by_cases h6 : i < 768
      ·
        by_cases h8 : i < 640
        ·
          by_cases h10 : i < 576
          ·
            exact block_512 (by omega) (by omega)
          ·
            exact block_576 (by omega) (by omega)
        ·
          by_cases h10 : i < 704
          ·
            exact block_640 (by omega) (by omega)
          ·
            exact block_704 (by omega) (by omega)
      ·
        by_cases h8 : i < 896
        ·
          by_cases h10 : i < 832
          ·
            exact block_768 (by omega) (by omega)
          ·
            exact block_832 (by omega) (by omega)
        ·
          by_cases h10 : i < 960
          ·
            exact block_896 (by omega) (by omega)
          ·
            exact block_960 (by omega) (by omega)
  ·
    by_cases h4 : i < 1536
    ·
      by_cases h6 : i < 1280
      ·
        by_cases h8 : i < 1152
        ·
          by_cases h10 : i < 1088
          ·
            exact block_1024 (by omega) (by omega)
          ·
            exact block_1088 (by omega) (by omega)
        ·
          by_cases h10 : i < 1216
          ·
            exact block_1152 (by omega) (by omega)
          ·
            exact block_1216 (by omega) (by omega)
      ·
        by_cases h8 : i < 1408
        ·
          by_cases h10 : i < 1344
          ·
            exact block_1280 (by omega) (by omega)
          ·
            exact block_1344 (by omega) (by omega)
        ·
          by_cases h10 : i < 1472
          ·
            exact block_1408 (by omega) (by omega)
          ·
            exact block_1472 (by omega) (by omega)
    ·
      by_cases h6 : i < 1792
      ·
        by_cases h8 : i < 1664
        ·
          by_cases h10 : i < 1600
          ·
            exact block_1536 (by omega) (by omega)
          ·
            exact block_1600 (by omega) (by omega)
        ·
          by_cases h10 : i < 1728
          ·
            exact block_1664 (by omega) (by omega)
          ·
            exact block_1728 (by omega) (by omega)
      ·
        by_cases h8 : i < 1920
        ·
          by_cases h10 : i < 1856
          ·
            exact block_1792 (by omega) (by omega)
          ·
            exact block_1856 (by omega) (by omega)
        ·
          by_cases h10 : i < 1984
          ·
            exact block_1920 (by omega) (by omega)
          ·
            exact block_1984 (by omega) (by omega)

theorem bounded_difference {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q < p) (hgap : p-q ≤ 4096) :
    ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ x ∈ l, x.Prime) ∧ q ∈ l ∧ l.sum = p := by
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  by_cases ht : p-q = 2
  · refine ⟨[q,2], by simp, ?_, by simp, ?_⟩
    · simpa using And.intro hq Nat.prime_two
    · simp; omega
  let i := (p-q-4)/2
  have hi : i < 2047 := by dsimp [i]; omega
  have he : 2*i+4 = p-q := by dsimp [i]; omega
  obtain ⟨a,hle,hpa,hpb⟩ := certificate i hi
  rw [he] at hle hpb
  refine ⟨[q,a,p-q-a], by simp, ?_, by simp, ?_⟩
  · simpa using And.intro hq (And.intro hpa hpb)
  · simp; omega

/-- For a fixed pair of odd primes whose difference is at least four,
the representation in A120397 exists exactly when the difference is a sum of two primes. -/
theorem representation_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hgap : 4 ≤ p-q) :
    (∃ l : List ℕ, l.length ≤ 3 ∧ (∀ x ∈ l, x.Prime) ∧ q ∈ l ∧ l.sum = p) ↔
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = p-q := by
  constructor
  · rintro ⟨l, hlen, primes, mem, total⟩
    have perm := List.perm_cons_erase mem
    have plen := perm.length_eq
    have psum := perm.sum_eq
    have pp : ∀ x ∈ l.erase q, Nat.Prime x :=
      fun x hx => primes x ((perm.mem_iff).mpr (List.mem_cons_of_mem _ hx))
    rw [total] at psum
    generalize l.erase q = t at plen psum pp
    cases t with
    | nil => simp at psum; omega
    | cons a t =>
      cases t with
      | nil =>
        have ha := pp a (by simp)
        simp at psum
        have hao := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
        have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        omega
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨a,b,pp a (by simp),pp b (by simp),by simp at psum; omega⟩
        | cons c t => simp at plen; omega
  · rintro ⟨a,b,ha,hb,hab⟩
    exact ⟨[q,a,b],by simp,by simpa using And.intro hq (And.intro ha hb),by simp,by simp; omega⟩

/-- A multiple-of-three gap needs primes in opposite nonzero residue classes modulo three. -/
def H1 : Prop := ∀ d : ℕ, 4096 < d → 6 ∣ d →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ p = q+d) →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

/-- For the other even gaps, the prime 3 can itself be a summand. -/
def H2 : Prop := ∀ d : ℕ, 4096 < d → Even d → ¬ 3 ∣ d →
    ¬ (d-3).Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ p = q+d) →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120397.main := by
  intro h₁ h₂ p hp hp5 q hq hq2 hqp
  by_cases small : p-q ≤ 4096
  · exact bounded_difference hp hp5 hq hq2 hqp small
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  let d := p-q
  have hd : 4096 < d := by dsimp [d]; omega
  have he : p = q+d := by dsimp [d]; omega
  have hev : Even d := ⟨d/2, by omega⟩
  have occurs : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ 2 < v ∧ u=v+d :=
    ⟨p,q,hp,hq,by have := hq.two_le; omega,he⟩
  have pair : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=d := by
    by_cases h3 : 3 ∣ d
    · exact h₁ d hd (by omega) occurs
    by_cases hprime : (d-3).Prime
    · exact ⟨3,d-3,Nat.prime_three,hprime,by omega⟩
    exact h₂ d hd hev h3 hprime occurs
  obtain ⟨a,b,ha,hb,hab⟩ := pair
  refine ⟨[q,a,b], by simp, ?_, by simp, ?_⟩
  · simpa using And.intro hq (And.intro ha hb)
  · simp <;> omega
end OMA.R_oeis_a120397_R1
