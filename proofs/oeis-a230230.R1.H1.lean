import OMAReductions.R_oeis_a230230_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((3 < n) ∧ (n ≤ 1003))) || decide (((e % 444 : ℕ)) + (2 * n - ((e % 444 : ℕ))) = 2 * n ∧ Nat.Prime ((e % 444 : ℕ)) ∧ Nat.Prime (2 * n - ((e % 444 : ℕ))) ∧ Nat.Prime (3 * ((e % 444 : ℕ)) - 10) ∧ Nat.Prime (3 * (2 * n - ((e % 444 : ℕ))) + 10))

set_option maxRecDepth 100000 in
theorem hgo : goW P 444 900 52086987762564983252535939827756256726534821028933145731029338093874978565023087303276536128485369517534873842506810832316765451255591828343550970073944496162957758861221001499192463040517615636339610134964679864171300704938649988449425121219519674833381165699091470512359495972699908874347380633348388653215200779553989044938563991400580607873817474840788841203666423523891130663127703618738933766383220967219538968579206156417821310585969542522350676756398896281239753039537301006619166022299024274340183564046167218231429814809064535353941667415695531389432778242946818390391599092527068174312536464624767872274008198316967955271556720705987824386439234368157832634971240695885085867464083994861365329776396677375034114383020863515806539850471888860978983159736857533271370378471222196965586113384275037680259258328829882837760736573771407831612234982694677823863997199391998410337219694125507023037900594251555495791572346806991203123357278566059580306887159981322187687312082424118592531637073497027169099199761007585984440214628865075800528254881144725797582588647906392624687583852369763789812501047483349143328032320027112936885187732970989998410631661774264929739165531072250141195494447766873268779313418676099994131927122939772524872393038092588690287889635693703307684431888314066585213485995289910948778819972715548503050238287317987692095079665409967311343235889095429231255587387384565277835948444552178654337162625966260165391804680818739960909008450769947977228715386855114718467836440226671014502076262995961245635344102260861459486709250456302945498243283053611922585531894754461087052691518650976601298282483184790115247242638477412115533921547298130125043811364982955713169632524516074025479121931821367952265028102186789742065932804413478411026222030649735000054912635120837181477029416193387752248706866913991645905042304068351301869885811218123482046129020611980186787227228475923717570092822247817228769891527279194236834962900688727586672190521550365820518933686132685199247378950010391741995313110721529202556098554151989393486178288108871709731659191795310346272416683359955228736072023602069386124800387447090367902271622798824891988952601201306820836119093756643263958630903510722472444832469857329761165609964809448187560039125272376683206928675964107817468635050124333166904510328446100940487614217999792097491944655636717603985413399560571685771705 4 = true ∧ goW P 444 100 86442433778071462629788855957313915549178285593108116350898317542302666735860318071918113132506970018440798894532444148813154264145348889517746112585712841519949831889407495276205010074266548499974443481956054395742763357725780788245484776376174612461158066450635 904 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a230230_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 904
    · have := goWS _ _ _ _ _ hgo.1 (n - 4) (by omega)
      rwa [show 4 + (n - 4) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 904) (by omega)
      rwa [show 904 + (n - 904) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
