import OMAReductions.R_OeisA229969_conjecture_3b_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 2) ∧ (n ≤ 1002))) || decide (0 < ((e % 4 : ℕ)) ∧ 0 < ((e / 4 % 297 : ℕ)) ∧ 0 < (n - ((e % 4 : ℕ)) - ((e / 4 % 297 : ℕ))) ∧ ((e % 4 : ℕ)) + ((e / 4 % 297 : ℕ)) + (n - ((e % 4 : ℕ)) - ((e / 4 % 297 : ℕ))) = n ∧ ((e % 4 : ℕ)) ∈ ({1, 2, 3} : Finset ℕ) ∧ (2 * ((e % 4 : ℕ)) + 1).Prime ∧ (2 * ((e / 4 % 297 : ℕ)) + 1).Prime ∧ (2 * (n - ((e % 4 : ℕ)) - ((e / 4 % 297 : ℕ))) + 1).Prime ∧ (2 * ((e % 4 : ℕ)) * ((e / 4 % 297 : ℕ)) * (n - ((e % 4 : ℕ)) - ((e / 4 % 297 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 1188 900 91364069415200744924329017839836372375062971986157421002052195993505706258290381623189764114428604237420098520608736466085173281153898682495584540417803754747781188988986405730839052549001175282748125825000543529583381081247917494899480565262127892957248706942629784791414773835631154741345798168547332403018249381289278682602495230645274934123069864097346551219965487173623504537756276860235121251603425321250473870072633136580015236223833125147822853139611355986736787128889176395097770011966740169189515091080731641753708484545592934562373390602546660165202761460870111716626750027560125892310704087503593818584877076933259014526308010441278348929302968901490998373710287432430732135013999547487256860809695268732873726729724122658564293715922812469048951955851183778027427798080065283888806372283766870776667473084814256657073046097902697616638996025309294154771073325018510989970008920513344634342906194393850317234646524441375294470025177323102014618464950919212694904174959398403621628922024236231769289495159683472552830999469012830477829564215967333347767317891183208527046402791249757249943893184909905970992653047529931160655599440865031643183743669074104922172987625095656770217095157034307131699319143705672800658323410824692843789985326618950192192923149542864421556504915470480584823895200333036172302869190242496967917713487941107620165566798075994122347427638572547206583615217971050431259668911716253520447869933931109750771280870945393626377089958390775147562709400286915909791472228143259452518519488162079078827223078692181447517526970877836477844116358111047297331354608646326978739293870761573410593167146613856133512240257262268731335105423034355633865114706720740458879932999224079242101182011601819793219526059501189920842525575620246542787430045486998319824212628531601310236262591860260116067252141005934064903032144002521552033744167393275697201259064541245176526939019644545607222405190139360061682721604321956853743916092601974530615918495091664301815088752284156000325037927383464014274510222451027549351247990788414464303934674629873816910688791306286829297391778614139076545887960938422489102861561856538549953757042015563339783570764043113748257802093861966106985471690479500789080214171807794506821562834838178678460553910034681297888182302159800957997111588182223934412450690746954738201645235301628583567772027064411161986408902270183552860327335800412713188016646462885402010085635869705098795357973713124585137571594601244228509272891270710978483145681794358022038707261219782110381856128615676119574150019737989484566505964655326162222126019258912169245809788974534095614789420954764777460445793987056202054591693961988530848722812950830927818204506447305522808302476423662145680917381516666364517831862189421566166315609545 3 = true ∧ goW P 1188 100 842164627057994683911987909342692979104227453250523859729276199690811747581837036030747520269563404469545195401678998063694976649333902822447283360528247270132862459989002011498481496295248732986802308928275695673929779289133797430590771013418170655060762334041923108301885645784339235168883090525126186337 903 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 903
    · have := goWS _ _ _ _ _ hgo.1 (n - 3) (by omega)
      rwa [show 3 + (n - 3) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 903) (by omega)
      rwa [show 903 + (n - 903) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, _, he⟩
