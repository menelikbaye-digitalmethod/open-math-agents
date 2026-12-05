import OMAReductions.R_oeis_a237819_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((5 < n) ∧ (n ≤ 1005))) || decide (((e % 390 : ℕ)).Prime ∧ ((e % 390 : ℕ)) < n ∧ (Nat.sqrt (n - ((e % 390 : ℕ)))).Prime ∧ (2 * Nat.sqrt (n - ((e % 390 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 390 900 163296350710855760090972725761663673480782443440468242499393955719798583222315225902145605432279993421148192844683689926122229752944839827879108257697839828570561892816504010895184931006327317108576063041705867795720203815627710881097936286489410566799206837592620717607202027513805131381971400303250700582242558502167471335832365069163178224556854120178747069783448380840306108615507091369753172756010029087424371229445867602244428070183354610486463128092218664009197475013564245292786061922049115054579237577683124652510092765939666506890589536666455336142184004882592475656238311956053168705495947250355106470630674354315731772164543926486423612802681241865142845609940767099019172745923407642107794968985903212031202982046712931927089978298402278156822601533676057466352210833562822926020005442972914187580818081073104832750027337525069042497377675726226386539376044273289637343092030306512581501043030597549095045878929635568108638063112922728301030979021259509629280945829153923993188817080314027218212566398875736991362438138502970711206999463508650827345674120769944384241205998460303802402384592365848926058314736326856932022294812434308951161588738688770516877027645331503744650133509504139038902217786191659895413017014009843053447696776457881873718198265589321395595425259287365753979454445766294764141110414694515368955285677541062386047175269234944872945740475686668205630691040273893447510071572228700047275384119205223462605175682064361764273284065410363018799178138615387404060488272812912028160201376028862959613746721330779385853911360620953158958442455127726535571555055788667262547412316262211746942130045920818164085836937084608563561993685229097795271453941590866240258905264679700338033281834098061004093705713308747691000004721679897843543969053720674263240755803771243661156379234054756369254827225930874872469083992748570107658175486014440140054836819338619824175726223282662292340419766341391550397849193203429681751014790418782639720473874234627196939345575616181309242704810735008007033567996179007345387068551842213233337075350636136223840664231947370839921436210197623162610876088831457482414207360780213483324077569234274833266107811360673803329207007728665977005409185694845334698953193313960165370574220191784981701787352037619128630609811558727863120089727161554095737111383910218978146529562982 6 = true ∧ goW P 390 100 3514753553908912864181762970518621841894027734964646341418953980425934148299339928868071559601301169615805624801260465645933786045273670055719386336839095888994666767281552940677744470169953550966571730733122378074234360933811041868880984348224749341614396397 906 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a237819_R1.H1 := by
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
