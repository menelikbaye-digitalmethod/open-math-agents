import OMAReductions.R_oeis_a187757_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 1001))) || decide (0 < ((e % 386 : ℕ)) ∧ 0 < (n - ((e % 386 : ℕ))) ∧ ((e % 386 : ℕ)) + (n - ((e % 386 : ℕ))) = n ∧ (6 * ((e % 386 : ℕ)) - 1).Prime ∧ (6 * ((e % 386 : ℕ)) + 1).Prime ∧ (6 * (n - ((e % 386 : ℕ))) + 1).Prime ∧ (6 * (n - ((e % 386 : ℕ))) + 5).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 386 900 22388447703437326451777454023557241180727594116570833566708163158021428863996863068143184352053266512772553190398629092256386374895717300535466430662575320781523850764125157985203659068838056986386287759112560321542536285751988150725376996887471854850192843696354560026399274952160384652594564687850146494228558976350791327802335254759597273548175553817470196920548834366740182170010784313654558266315027660103689196030000512017188024465078024469926897628981587557875960220870921568048131723921602167261459614709324056612852406425443185658344236533422010868644311574668147890645607838456378124402130265367668517813017853810553180945374450034390384052111277391828421457871478992971491750424157478292496034853271222702979519961826902594591401378453998775807831397834047608784318002286908237318317471126570583838963317169163686348020267894193578414351925709347071131398502929513638839842041964374933505483513011198000077913832371923908068006172119410555086011741456227679440154338329975562829655663213732666150354895146973025721811219539898293630581929027769269088289702456194000600388199332119647515580455345197354060396121434039139383295688512734970687702637356223310052845892918151143092058524839392944908973430405408416963526985551391298858884389415217750591382480658274059131897047333054200976472716387419625579671922569307861804720851707013220463761544832805521942414833088289063412256345102450005059905889012548686356576102872865047582385165797893363436827464090632944937064626219511566384188219950290184730753785743220599959108059035589967469408111623701287602676135435816655221325365114406307498049578597306848276603859984340898357648018522925471349475235297570957723164775952428482599787961257730175899343342419707735362857377072059969944980785162298809459456084980340642763259472787910455332452485963229077014515065333404176900473440340017579721622572112841235166506535695336892818123604176818981619568808473590883878383511684961246405334783609131525399201890397248749371629446512924146984371638460057848964129723587030165343603102816888789683123977162346663815619732284141019047026736903112403790561986704439911120670931009346998072395823571353844626416604811004921627293833582474844859838667059765321907434201409445831581605933876533028448284716090417670373981365991308619921011840564147991808727626619037026476033575 2 = true ∧ goW P 386 100 296768995869445487475441904841877354361534984816126878798646946835940828470180372691100149096728375362482443905170000745305612245809068895855078885626547675512374963388797450801190927163585051121467716584934159909853023412226248052319905375326484490328273072 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a187757_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
