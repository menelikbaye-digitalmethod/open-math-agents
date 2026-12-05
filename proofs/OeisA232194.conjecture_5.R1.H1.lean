import OMAReductions.R_OeisA232194_conjecture_5_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((n > 1) ∧ (n ≤ 1000) ∧ (n ≠ 8))) || decide (0 < ((e % 76 : ℕ)) ∧ 0 < (n - ((e % 76 : ℕ))) ∧ ((e % 76 : ℕ)) + (n - ((e % 76 : ℕ))) = n ∧ (((e % 76 : ℕ)) ^ 4 + n * (n - ((e % 76 : ℕ)))).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 76 900 640282490538083061654879661146338647531570584493935929864758457549639909935216269593355747399933517149929761761605701003798209138589599153602367161848576901948829858640443271070665790618858408644478136943960017643016856860305390775638473187042946544930494990954792637658791565775113984291967538938106486942515589349165053128833057178691369535016886633138520541968030888346680191707700084465142235203195615519013905705793911073016446954265950637418821023976544435334659967928089879428852580885418944347064969853473042163750881844609924719571021429283658865065016836386661413053093922665916565408641886110434332666737023706242132289514430793081910787902295556556845185925856856903515547248241308908432881582882861465290701354579053408120011483365795774079608266820611493154688679812253864862799364704677081719925729640173533638363039605152625824162430965726658526513025557570043596946856025796008695719004941446671534990429971153061875125787103906513100103217435199051601345997716173300899585646489237702868707617718358329818641897649369914195802267971094986304092569963401351756555233025951109215609722518030696128454526399609260305799028391423250726927543846369142985751569564271634512890152588661781012578133907108548811521191916613389657147007061550481777947320113380183739399785526854614334476981842996140604909892101251618904853569373501997565919133606219671284770368554266159828518442699614224491631379280763503588845283878655529650419566270304159175834611191911623345718419517878750417269148860935503777911353659147259992109158357383391428692912115903568849914750839970727764732351986054417214357622123230656870283411793414737508590998020076386821379478361741170150653756537670441982301 2 = true ∧ goW P 76 99 63229672203008388392354807500923123406256188689022782999752898614393253960122689814626318522794712742841916143251437027371223171853274754091972143827330821827336451158416896272775133073 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_5_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
