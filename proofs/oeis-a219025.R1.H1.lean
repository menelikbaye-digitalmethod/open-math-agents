import OMAReductions.R_oeis_a219025_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((6 ≤ n) ∧ (n ≤ 1005))) || decide (((e % 350 : ℕ)) < n ∧ Nat.Prime ((e % 350 : ℕ)) ∧ Nat.Prime (6 * n - ((e % 350 : ℕ))) ∧ Nat.Prime (6 * n + ((e % 350 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 350 900 144330987322740125184194097484149740127916376301329746673847813883610697585274141773058140231020017659136933281102314028819452565306384137393400138960230800336096687661801040480956181890562380201810677702760843119185439863374429185305577649674135368551106494321068698289672998424981721521616717679272762168543811201608112622218055314646566865907418775362958452798678834211510376196301886639117108762466709536776062423359076099862843419204460940931047794091638802462548309462436839198204086738066085204947182506007767912984327186865742361472777511538717381428148213643114156775743321264799964341261722091566474461943371813201337331792894187724801286117764054184017436680497909162958810718645079147849898643692078870338999133206420170518916879133390518321698745005692853446348933429490774588068821085232037901247039655399759876170435893605645784183158747393995932706986526800356501130599680122199452933485005067594294580961404881313374740954865636996535993651841980471360170161755253009398802427059718367753393434394123944538518544047684139404971382149519235561893583027584705942021796582139524846059773659087235531172493381386134999823346924583319828883867755957836077507756727686009433074131408160406381812459562144462580984870951985114971450861146081375686645494210536738091080726419277771459948360868338364753740294075280332674274754005790343566547073689595673665687908495242090775689719535425203197664371158100063271569331054517128910293897360901589337612611470579380249808439059084794252071499910461692610400211738526400429169572083111716856587024227006302711167988745298710464327053668024725562157336744796566916789247068163259920268521527987475163055695626780060345567815075577283458317160671448682406897306988399987215321900205255557192887655419389562389827193641317711269474197388199575006973332243583574103572234075443919391515911045105570682579870347544128411549901402419957374325000450097676135134587363809180273796074714405649319065434392008256747866232079066750782190852234327731988775811022266814943569806749316922662962600576095411473207783984257176394882721135690519023377052660342426793089481449484659981772423001022706452684615068550645229607336705319350896864466099774527383468420156570500119754995118102938692146786995713556153988222831961221364483502024516819406989255 6 = true ∧ goW P 350 100 16794485844865187102122519990054015085155465130922259179828918448007997799036115339317525125211593464412918466529615559547872555320115558973380977989909019744995990285933488106196625486254967516185902480186599245577019894801797454618757492771812363687655 906 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a219025_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 906
    · have := goWS _ _ _ _ _ hgo.1 (n - 6) (by omega)
      rwa [show 6 + (n - 6) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 906) (by omega)
      rwa [show 906 + (n - 906) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
