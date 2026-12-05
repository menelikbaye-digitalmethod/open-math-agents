import OMAReductions.R_oeis_a229974_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((3 < n) ∧ (n ≤ 810))) || decide (0 < ((e % 7 : ℕ)) ∧ 0 < ((e / 7 % 751 : ℕ)) ∧ 0 < (n - ((e % 7 : ℕ)) - ((e / 7 % 751 : ℕ))) ∧ ((e % 7 : ℕ)) + ((e / 7 % 751 : ℕ)) + (n - ((e % 7 : ℕ)) - ((e / 7 % 751 : ℕ))) = n ∧ (2 * ((e % 7 : ℕ)) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) + 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 751 : ℕ)) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 751 : ℕ)) + 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 751 : ℕ)) * (n - ((e % 7 : ℕ)) - ((e / 7 % 751 : ℕ))) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 751 : ℕ)) * (n - ((e % 7 : ℕ)) - ((e / 7 % 751 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 5257 807 15699952953866173099249410698873892860460838726682709841645740538946555300839156479080825796442266243380944650214211656289207352671717205975073947617368019206763263859819785366981455762128501517128999946079901029792106232197138957405690771100806511276775658963504257450957865179097679315425792033684812677853155634957944093933299248619836554795917978292017314605829437945462920692720358239747360539692061666400371300163533252462804620635815738888012520691620749035603554327788801576292725994699298191297865801777724093097009284461214369468797339731595915035074504769055486896274231029637118878177421201362269875659428824882580775229532490117312629859832686807735267209995372496608342839371143543863966920284456532589764398856979028575933053927940779818540529053052084201419752887109060608925664202711725517280766839609934273682313145427727160853049236706320412340494948707404598965742976436632246821362923241424565212699813776277645423747192718131779401805320394909008085855003138379480236914803875128306528475589428667467789878437861618934715049734448391899827503276373828762423535347456001438742601027682260826341768432013522757030184166422806773177901570666204803291572769558437107975097708554554707801078959788824212214473782845243635763174211309188935143583055153354971748992779731048541790076020648798615221191017910634683463891130749837191694694633819933092947843845680398007708866648061986329867903804918613966733085404889143767971736927306412748029749491371247136734206153463964563273015309956300174758308498294304668662166425863910489010744615209034763549670744282975609829006431206169338506798341509152055176458137383257795986434385687934117497031937757865882165095414540022682510776439784265294979408014071183915919602061380963817853122532243675575155258934890466313277475009283869866174500278412607412951854509874839643572141532826919016351103828156464591520610959991422934626359221515020197449642822920503987218177108430710985450539285562694059383321267875404322032219775865514558708734419545340196860089152266243409388683062223805576046554026402417813886235770861864822879480657469990097796648873187125736213474049719325731242236314594183871764848195950565211331215330886858208046763058076031992284210871506145121928389008442509050177484123108877852187244080785606243407490913941128242121525731774946730832283310698199172160692595384087319443528154722759914108460588879114030427433523252135645221253432139229569843997169572869472705532898635164936144547055794181656884689486582228152794786507165955729596877001073961663132890125300538554865834167324901294390519355740168346754766669913629228319569602155145838759420399122764914436830317050400645112649837066747049263620450125887364057639316266953783965403432435187134510262855201745694505149679297514532322177779150868437005424844704339539247461528160393344489240848827155131688703971783068845163488615519022909957591337496065641744328851394214335118348151442902082888131448532032774145007717593621864044702584798053793863853498455562502 4 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a229974_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have := goWS _ _ _ _ _ hgo (n - 4) (by omega)
    rwa [show 4 + (n - 4) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, _, he⟩
