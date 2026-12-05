import OMAReductions.R_oeis_a014091_R1

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((2 < n) ∧ (n % 2 = 0) ∧ (n ≤ 1002))) || decide (Nat.Prime ((e % 74 : ℕ)) ∧ Nat.Prime (n - ((e % 74 : ℕ))) ∧ n = ((e % 74 : ℕ)) + (n - ((e % 74 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 74 900 52254525438599584876573693690684776712064243834940312427540328796765255397050372867054914261344122792155700285046010367482396734091031000861700132553830015740896171959720488674386010110482318118937035607877218519869112655864843829957121980481699749654740430310677747818443792587035688021053015578984552172825105882482569150337805126396563720067292659414864263439883327167950774021137838082817502899576910161863648061070345898841794753172884256604651923730276676981474967569544628604872099876913760358773359154076239434627825599024718186689222273502891200713059733676708384600910177979232793611130785583283389933299625140859546305799607742573483615698072721104263753325609886618607423967261561775230077097956809295146733015041854790281411786743950664581274960572123821318344111145408736666840523788116872476657935860525110001112660918780541403669135931030570821804670546288663893805917195022987673331511228579339762606897423750155313734591930932880552196903954132830332492827989890573246607854071933387045660824809050936686886046845964596246434907989624880066103137178403879922466335241880458571691332670470319369053091217935262900281907666312474661425745753770670024139541892710966358882930529349828542942695524972011729415609130250311413808903166468920381319963907937650721470882510850860044749699163306034010403553795853018459550623424426785027638458004574606243366748267165228082960471470250457468684739101113968417309869571937177609864394568679020555910832514658852155792906636570555725986211022825471557545569639823012003051716333044976755682651984502372763142464002420453815556414937940006921761231054931824385131376593400987177432488528848236667475044667709720558784915012268 3 = true ∧ goW P 74 100 566184349753863242824556200511708322520231123585073650589512970887350838782976822189139444883130831240729216635749344565541100394586859551618713157421882748797965113051981506830034048770 903 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a014091_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 903
    · have := goWS _ _ _ _ _ hgo.1 (n - 3) (by omega)
      rwa [show 3 + (n - 3) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 903) (by omega)
      rwa [show 903 + (n - 903) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
