import OMAReductions.R_OeisA232194_conjecture_3_R1
import Mathlib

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 0) ∧ (n ≤ 1000) ∧ (n ∉ ({1, 30, 54} : Finset ℕ)))) || decide (0 < ((e % 156 : ℕ)) ∧ 0 < (n - ((e % 156 : ℕ))) ∧ ((e % 156 : ℕ)) + (n - ((e % 156 : ℕ))) = n ∧ (n * ((e % 156 : ℕ)) + (n - ((e % 156 : ℕ)))).Prime ∧ (n * (n - ((e % 156 : ℕ))) + ((e % 156 : ℕ))).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 156 900 79107083529772883131601823848777792998111741225900652425300568023935241617314407055445177303472876979169135273006316116627542950388186280766784234333100041611312024724974977352606282915387798159643946061481037125862455830308043498858089117170137656429473283830288846811647244150596587615583471579616238923193225965792726373356504412695311154881743337345066748022975719133776062887371372328301976444846424347656592708852083037700629011826494224566150861579345059224111421679848918075541291328770924123832567599929004765375069441297067318793477751551647228592200932095162871720220596910939635899221613556825738440777671046260714759274836082209094783086860672319679546531263383952336710505301985204878984789231029656248188190466635599278490680515914628453413830662991783348569391110811860072258162623607529326011849001166745174963761501428577993462623180051571999463820792762743161533093702861916068354509991693549586307236303354914345255644687750257490918082531774733282378971402170103031357418022278782269394029743056619227223608569289618865012165023838973041003278948601648678275868242057910812902082729011420241926064004698631710318104274783479404023188130607988294497483489910062735995920127235969801648046281348262534357530491950122976230644585134933562578056596637424545466875554830047353025537821466132890307839885659263225790317757834066901820548589107957768185954542556998590027395545728129766333772352017606931939376999305575633872087754897509435832311713292247602124050170128849668777105057867619449366043637807593924988523219031260971001505102176732529146312094145469315447507472729340172442840672040249910299173246764261915818565001450061594970745900839005319605462075023378835791987076919561333314102401579112431170267360089058878165382485255702007107392484100877701169594779180282879970834435570462256880669779125072077618387511496551249222163265328657218531411649128016496174461381317646347676933982317275407661635948251161609508198311186827175823545186941804 1 = true ∧ goW P 156 100 303591582100757919939698145678446726673436560278162112366568254156183364252270515322623607643644673277291768149503143826170765610483903515314833281925904550861607247950211460093866641374900518355601068339333658172028264 901 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_3_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 901
    · have := goWS _ _ _ _ _ hgo.1 (n - 1) (by omega)
      rwa [show 1 + (n - 1) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 901) (by omega)
      rwa [show 901 + (n - 901) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
