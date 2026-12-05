import OMAStatements.S_oeis_a374908

namespace OMA.S_oeis_a374908

private def rawScore (n : ℕ) : ℕ := ((Nat.digits 10 n).map digitSegments).sum

private def close (u v : ℕ) : Prop := u ≤ v + 4 ∧ v ≤ u + 4

private theorem add_close {u v : ℕ} (h : close u v) (w : ℕ) :
    close (w+u) (w+v) := by
  unfold close at *
  omega

private theorem raw_cons {n : ℕ} (hn : 0 < n) :
    rawScore n = digitSegments (n%10) + rawScore (n/10) := by
  unfold rawScore
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : n ≠ 0)]
  simp

private theorem raw_unit (n : ℕ) : close (rawScore n) (rawScore (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=0
    · subst n
      unfold close
      decide
    · have hr : n%10 < 10 := Nat.mod_lt _ (by decide)
      by_cases h9 : n%10=9
      · have h0 : (n+1)%10=0 := by omega
        have hd : (n+1)/10=n/10+1 := by omega
        have hq := ih (n/10) (by omega)
        rw [raw_cons (by omega : 0<n), raw_cons (by omega : 0<n+1), h9,h0,hd]
        change close (6+rawScore (n/10)) (6+rawScore (n/10+1))
        exact add_close hq _
      · have h1 : (n+1)%10=n%10+1 := by omega
        have hd : (n+1)/10=n/10 := by omega
        rw [raw_cons (by omega : 0<n), raw_cons (by omega : 0<n+1),h1,hd]
        have hc : close (digitSegments (n%10)) (digitSegments (n%10+1)) := by
          have hh : n%10 ≤ 8 := by omega
          interval_cases e : n%10 <;> unfold close <;> decide
        unfold close at *
        omega

private theorem raw_power (n j : ℕ) (hj : 10^j ≤ n) :
    close (rawScore n) (rawScore (n+10^j)) := by
  induction j generalizing n with
  | zero => simpa using raw_unit n
  | succ j ih =>
    rw [pow_succ] at hj ⊢
    have hpos : 0<10^j := by positivity
    have hn : 0<n := by omega
    have hm : (n+10^j*10)%10 = n%10 := by omega
    have hd : (n+10^j*10)/10 = n/10+10^j := by omega
    rw [raw_cons hn, raw_cons (by omega : 0<n+10^j*10), hm, hd]
    exact add_close (ih (n/10) (by omega)) _

private theorem score_power (n j : ℕ) (hj : 10^j ≤ n) :
    close (sevenSegmentTotal n) (sevenSegmentTotal (n+10^j)) := by
  have hp : 0<10^j := by positivity
  simpa [sevenSegmentTotal,rawScore,show n ≠ 0 by omega,show n+10^j ≠ 0 by omega] using
    raw_power n j hj

private theorem score_down_blocks (base k : ℕ) (hb : 10 ≤ base) :
    sevenSegmentTotal base ≤ sevenSegmentTotal (base+10*k)+4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := score_power (base+10*k) 1 (by simpa using (show 10 ≤ base+10*k by omega))
    have hb' : sevenSegmentTotal (base+10*k) ≤
        sevenSegmentTotal ((base+10*k)+10)+4 := by
      simpa [close] using hc.1
    have he : base+10*(k+1)=(base+10*k)+10 := by omega
    rw [he]
    omega

private theorem barrierStep (x y k : ℕ) (hx : 10^(k+1) ≤ x)
    (hy : 10 ≤ y) (hs : y ≤ x+10^(k+1)) (ha : x%10=y%10)
    (hb : (x+sevenSegmentTotal x)%10=(y+sevenSegmentTotal y)%10) :
    y+sevenSegmentTotal y ≤ x+sevenSegmentTotal x+10^(k+1) := by
  have hp := score_power x (k+1) hx
  have hz : sevenSegmentTotal (x+10^(k+1)) ≤ sevenSegmentTotal x+4 := hp.2
  let top := 10^(k+1)
  have hm : 10 ∣ top := by
    refine ⟨10^k, ?_⟩
    simp [top, pow_succ, Nat.mul_comm]
  obtain ⟨c, hc⟩ := hm
  have hd : y + 10 * ((x+top-y)/10) = x+top := by
    change y ≤ x+top at hs
    omega
  have h := score_down_blocks y ((x+top-y)/10) hy
  rw [hd] at h
  change sevenSegmentTotal (x+top) ≤ sevenSegmentTotal x+4 at hz
  change y+sevenSegmentTotal y ≤ x+sevenSegmentTotal x+top
  omega

private theorem displayLower (x : ℕ) : (Nat.digits 10 x).length ≤ sevenSegmentTotal x := by
  by_cases hz : x=0
  · subst x
    simp [sevenSegmentTotal]
  · simp only [sevenSegmentTotal, if_neg hz]
    have h (l : List ℕ) (hl : ∀ z∈l, z<10) : l.length≤(l.map digitSegments).sum := by
      induction l with
      | nil => simp
      | cons z l ih =>
        have hv : z<10 := hl _ (by simp)
        have hc : 1≤digitSegments z := by interval_cases z <;> decide
        have ht := ih (fun w hw => hl w (List.mem_cons_of_mem z hw))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact h _ (fun _ hx => Nat.digits_lt_base (by decide) hx)

private theorem leaps_pos (x : ℕ) : 0 < sevenSegmentTotal x := by
  by_cases hx : x=0
  · subst x
    decide
  · have hm : (Nat.digits 10 x).length ≠ 0 := by
      simpa only [ne_eq, List.length_eq_zero_iff] using (Nat.digits_ne_nil_iff_ne_zero.mpr hx : Nat.digits 10 x ≠ [])
    have := displayLower x
    omega

private theorem a_mono : Monotone a := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [a]
  omega

private theorem index_lower (i : ℕ) : i ≤ a i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := leaps_pos (a i)
    change i+1 ≤ a i+sevenSegmentTotal (a i)
    omega

private theorem trap_result (N p i kz : ℕ) (hp : 0 < p) (hin : N ≤ i)
    (hkp : 0 < kz) (hsize : 10^kz ≤ a i) (hstart : a (i+p) ≤ a i + 10^kz)
    (hper : ∀ n : ℕ, N ≤ n → a (n+p)%10=a n%10) : False := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kz ≠ 0)
  have hten : 10 ≤ 10^(k+1) := by
    rw [pow_succ]
    have h : 0<10^k := by positivity
    omega
  have bound : ∀ t : ℕ, a ((i+t)+p) ≤ a (i+t)+10^(k+1) := by
    intro t
    induction t with
    | zero => simpa using hstart
    | succ t ih =>
      have hx : 10^(k+1) ≤ a (i+t) := le_trans hsize (a_mono (by omega))
      have hy : 10 ≤ a ((i+t)+p) := le_trans (le_trans hten hx) (a_mono (by omega))
      have h0 := hper (i+t) (by omega)
      have h1 := hper ((i+t)+1) (by omega)
      rw [show (i+t+1)+p=(i+t+p)+1 by omega] at h1
      have hb := barrierStep (a (i+t)) (a ((i+t)+p)) k hx hy ih h0.symm h1.symm
      rw [show i+(t+1)+p=(i+t+p)+1 by omega,show i+(t+1)=i+t+1 by omega]
      exact hb
  let T := 10^(k+1)
  let n := i+10^T
  have hn : 10^T ≤ a n := le_trans (by dsimp [n]; omega) (index_lower n)
  have hw : T < (Nat.digits 10 (a n)).length := by
    by_contra! h
    exact (not_lt_of_ge hn) ((Nat.digits_length_le_iff (by decide : 1<10) _).mp h)
  have hs := displayLower (a n)
  have he := a_mono (by omega : n+1 ≤ n+p)
  change a n + sevenSegmentTotal (a n) ≤ a (n+p) at he
  have hh := bound (10^T)
  change a (n+p) ≤ a n+T at hh
  omega

private theorem tail_score_list (l : List ℕ) :
    (l.map digitSegments).sum ≤ 7*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h : digitSegments x ≤ 7 := by
      unfold digitSegments
      split <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem tail_score_upper {n k : ℕ} (hk : 1 ≤ k) (hn : n < 10^k) :
    sevenSegmentTotal n ≤ 7*k := by
  by_cases z : n=0
  · simp [z, sevenSegmentTotal]; omega
  · rw [sevenSegmentTotal, if_neg z]
    exact (tail_score_list _).trans (Nat.mul_le_mul_left 7
      ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn))

private theorem tail_room {k : ℕ} (hk : 3 ≤ k) : 7*k*(k+2) ≤ 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith only [ih, hk, Nat.zero_le (k*k)]

private theorem late_block_large (index_le : ∀ j, j ≤ a j) (N p : ℕ) :
    ∃ i k, N ≤ i ∧ 1 ≤ k ∧ 10^k ≤ a i ∧ a (i+p) ≤ a i + 10^k := by
  let i := N+10^(p+3)
  let k := Nat.log 10 (a i)
  have hbase : 10^(p+3) ≤ a i := (Nat.le_add_left _ N).trans (index_le i)
  have hk : p+3 ≤ k := Nat.le_log_of_pow_le (by decide) hbase
  have hi : a i < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have room : 7*p*(k+2) ≤ 10^k :=
    (Nat.mul_le_mul_right (k+2) (Nat.mul_le_mul_left 7 (by omega : p ≤ k))).trans
      (tail_room (by omega))
  have walk (j : ℕ) (hj : j ≤ p) : a (i+j) ≤ a i + 7*j*(k+2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hprevious := ih (by omega)
      have hdelta : 7*j*(k+2) ≤ 7*p*(k+2) := by gcongr; omega
      have hx : a (i+j) < 10^(k+2) := by
        rw [pow_succ, pow_succ]
        rw [pow_succ] at hi
        omega
      have hscore := tail_score_upper (by omega : 1 ≤ k+2) hx
      rw [Nat.add_succ, a]
      nlinarith only [hprevious, hscore]
  refine ⟨i,k,Nat.le_add_right _ _,by omega,Nat.pow_log_le_self _ ?_,?_⟩
  · have : 0 < 10^(p+3) := by positivity
    omega
  · exact (walk p le_rfl).trans (Nat.add_le_add_left room _)

private theorem late_block (index_le : ∀ j, j ≤ a j) (N p : ℕ) :
    ∃ i k, N ≤ i ∧ 10^k ≤ a i ∧ a (i+p) ≤ a i + 10^k := by
  obtain ⟨i,k,hi,_,hT,hp⟩ := late_block_large index_le N p
  exact ⟨i,k,hi,hT,hp⟩

private theorem conclusion :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) % 10 = a n % 10 := by
  rintro ⟨N,p,hp,hper⟩
  obtain ⟨i,k,hi,hk,hsize,hstart⟩ := late_block_large index_lower N p
  exact trap_result N p i k hp hi (by omega) hsize hstart hper

end OMA.S_oeis_a374908

theorem OMA.solution : type_of% @OMA.S_oeis_a374908.main :=
  OMA.S_oeis_a374908.conclusion
