import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1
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

def pt : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k + 1, a => pt k a * pt k (a + 2 ^ k)

theorem pt_fact : ∀ k a, pt k a * a.factorial = (a + 2 ^ k).factorial := by
  intro k
  induction k with
  | zero => intro a; simp [pt, Nat.factorial_succ]
  | succ k ih =>
    intro a
    rw [pt, mul_comm (pt k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]

def pf (K x : ℕ) : Bool :=
  if Nat.blt (2 ^ K) x && Nat.blt x ((2 ^ K + 1) * (2 ^ K + 1)) then Nat.beq (Nat.gcd x (pt K 0)) 1 else pr x

theorem pf_iff (K x : ℕ) : pf K x = true ↔ x.Prime := by
  unfold pf
  split
  · rename_i h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have hF : pt K 0 = (2 ^ K).factorial := by simpa using pt_fact K 0
    rw [hF, Nat.beq_eq]
    generalize 2 ^ K = B at h ⊢
    have h1 : 1 < x := by nlinarith
    constructor
    · intro hg
      by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hl : x.minFac ≤ B := by
        by_contra hc
        have : (B + 1) * (B + 1) ≤ x.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial h4.pos hl)
      rw [hg] at this
      exact h4.one_lt.ne' (Nat.dvd_one.1 this)
    · intro hp
      exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
        have := (hp.dvd_factorial).1 hd; omega)).symm)
  · exact pr_iff x

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pf_iff 13 x)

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

def P (n e : ℕ) : Bool := decide (¬ ((3512 < n) ∧ (3568 < n) ∧ (n ≤ 4500))) || decide ((n + (e % 3571 : ℕ)).Prime ∧ n < (n + (e % 3571 : ℕ)) ∧ (n + (e % 3571 : ℕ)) < 2 * n ∧ Nat.Prime (n ^ 2 - n + (n + (e % 3571 : ℕ))) ∧ Nat.Prime (n ^ 2 + n - (n + (e % 3571 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 3571 900 73824001481313775936944568224852137460900437902851365633785558072812483164085942851006876937995058446529457677885793290516765963327283855641925429020740607170159543476891845082998713453829782045482263580433816541603105249051539464619055126370614562726654920019791796333835397413310352189858430373218792076937731702045100258571653030282522863647242365956312416890818953546380155646256209873764959220255019010910331361891223484551262624093196315131095687881650098220639985538860670282796713813065462586055348029149078037359154658220721818450770538932619228092616161813132351752441664008789837240870521764536699175766773975085243422010685857315550771827923353593183760572791379536581074649394433439017861792666721154128767164553712799948376177241552300501418076277410850819512276545703791326389750059061187469209025778316675482841444475953234367574150806322809393649121008909314859892097613198981750867755278014991646998984129249579171115123068847975011672275746830898827302413534172231546270034369082091492485885993316182320431791039719940366176789481717024031262436693552241576716314245555568930109189031856286046687458691284689553005858265537139785976682825979890444294029026424771808027610888705196943681076932419563934771787181378927749086850284424823421105656756711578380588123423309140552358267521126728492174946010279985072713187301416800739408861895414892183947441733557733489408945143567414133345758614605779250323235845648026092877844613091034737681031151414604700303779653104383127913891667466975873442144402617463166608785532861129942052378460768230742085237928695075061207368765948577326966442606791765675027821332879744506368602735314408684293663844085851415188487183089000403231203428210807080158465363783512286806660092095060894960801857551457386083072237339443541789640934409919201186935796059945129712468936406781399412665095046124987056361742993939196929332054695929519151799594455260764280484938074137477890828390205130090841031664713745544646423572525169665140109394961265588669289154247253802703831351633034002540799738558946868411841121503401307033224492571683762452194706228359633454251043345502720451773037983228272574794926527344237645188439573521805814052167502779813029856624949972132807190598350776869884460022894376007403589349325461865543929234883924241414282799421637965292438821537069058803272141647339801349936710557322402127294279692312486357743924250311289496367058402329900403033096713613216979914440003055559254133531238341466443048582935641893389124210541068666914087149415309540992419302494287913526471740785273869735109383614059977757502941513099792200730664156155518070199439080603706267296059315806002216798340526361501579662714157852925823061375189039494713608734922301713555824003468177026225909585281939196257033638483141995857557724530321401415402993228450893071557541635555449889523779080290665018149928067049398520361157964874212533840144684260142671273037450010105772941348214393523169846571259826337121250679493579949051720662423468139013771477038834426578200812585087186725475841332015997077723253902045569486927732086140186786162943793908259448184045858945904258330735615158554219930983612852863076489502667406322530402533279269590945673106687100 3569 = true ∧ goW P 3571 32 22335016736304080321222810607380837385534201626401848469684005275989978895421191257719813733278667839534618681410 4469 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R1_H2_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 4469
    · have := goWS _ _ _ _ _ hgo.1 (n - 3569) (by omega)
      rwa [show 3569 + (n - 3569) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 4469) (by omega)
      rwa [show 4469 + (n - 4469) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, he⟩
