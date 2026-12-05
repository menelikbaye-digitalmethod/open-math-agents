import OMAReductions.R_oeis_a234451_R1
import Mathlib

/-! Finite range of A234451: for `10 ≤ n ≤ 211` a witness `(k, m, e)`. The triples are packed
twenty-one bits each into one numeral; the kernel extracts them, checks the totient equation and
runs the trial-division test for `2^e + 3`. -/

/-- The witness table: `k` in bits 0..7, `m` in bits 8..15, `e` in bits 16..20, per `n` from 10. -/
private def W : ℕ := 48833628697787875866778181348990768346052404054373142324927723440318366213958338136104364173628459609300241706417733751712515658808249715075319095429815080839557103885049310448637145469480599327247873733909277331178656728371780152357668761531994424965593895720096248877397818807687653860945421908190491810306532612645526676736072041259155109408933161514099162248051590778231669521320532836559077293042218695467793912569277841846722319883118495124673511246777637998272596604557746090504831242867243764409275311225340772745849196051119275774927093725508870509846097437908326496389362004882529849408784222712718207083769338089599981116008394829548736593853499200718757126329710158692032653163499131244805152772926470194032030599132398030487957491823880646503413397812766165522553582561807450002785139312468652841173278484996756994370892936763312458250919149843349120113019175604665037558363476123428778284900430198543694552564159131637689798335871362181727505505956474778479786669556850469280619912077519674537660484772976284025137956878242238984614103395491429980840831955735081352711517421128577778378968781544092892918149376528009021158907326735544946870043365010342945137848660617016189452449085706063558953529713546265026700142097265934107794710675717566166405991107943073539

private def wk (n : ℕ) : ℕ := W >>> (21 * (n - 10)) &&& 255

private def wm (n : ℕ) : ℕ := W >>> (21 * (n - 10) + 8) &&& 255

private def we (n : ℕ) : ℕ := W >>> (21 * (n - 10) + 16) &&& 31

private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (fun m hm hlt => by omega)

set_option maxHeartbeats 8000000 in
private theorem charac (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 211) :
    0 < wk n ∧ 0 < wm n ∧ wk n + wm n = n ∧
      3 * Nat.totient (wk n) + Nat.totient (wm n) = 6 * we n ∧
      pr (2 ^ we n + 3) = true := by
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a234451_R1.H1 := by
  intro n h1 hn
  obtain ⟨hk, hm, hsum, htot, hp⟩ := charac n h1 hn
  exact ⟨wk n, wm n, we n, hk, hm, hsum, htot, pr_sound hp⟩
