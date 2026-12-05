import OMAReductions.R_OeisA232194_conjecture_6_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((n > 5) ∧ (n ≤ 1000))) || decide (0 < ((e % 331 : ℕ)) ∧ (n - ((e % 331 : ℕ))) + ((e % 331 : ℕ)) = n ∧ (n - ((e % 331 : ℕ))).Prime ∧ (n * ((e % 331 : ℕ)) ^ 2 + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 331 900 38375579263191992791499738628542214023152883519304856633823180937206230350297808097805955318967048316417026265600213808919080169912817385483561121523719717936757951933464128942203035545110961256557278050280981941608580870703947351017121161878843424318863002477691738432769804698151376284887347895606768362061049760919214327169042733826635997685309917263749853226358465491428560915058078190981306117854478611807764179929675188110317640677455676566771819746074693223982927962975775185080593675012861186696772727460290449260102651006055814573900055138106660292009086760317164071703029537243736080784170656863828502986669789831891753971936339483956298674738356684064560559872238447740003900778880578393678464020871530586217169918679197556494136703707007806281828778060717671944097136517239332781341710047060358083631793413324831505087936833736014125481432504456061307713440526976419915348934764434539236809863330114342897423600209938474054509713052660351143461801750832776816878317895656302721590738440432028109086748141478470223222889717230988609879584593307519760502917760650553914390467083115537350042780808405216872912213217226282835638486190796826105989972717164525534320931753003870796646171613349885595573879585246292663960034490658790650783889979659545543980760058244312097124389946585510102842756743752191162746240278605022455365150806380944019007368123099332433732797278309022034694296022772752769913584765967188175154286783002866738782728627098561706303197279182810643399460847516256355375811712961242056907108183780700357434296214374024531071502125488632896752243224824944149922480317929338091865128182121593928419542870261902950967377316481302377353892451555468848690948676564831031623759918940110342302517865372095295064265729303178052243947757978928294415316233430593854017200337950574574157630172978237350777917262266500301343663856193596618037368119641706121112042225770285092449032300467991051250373850806249170194907389843191002132709134820058773867096035710010099916012551297049164587143113881590992846382884603242775539082858154504369771910621447434048226845296310743298189959961025682568549391999697553914955617832126054612755527818046285073789496020346728166192571842180761022090019029054338913878207465021381450107597688608572274730211249503471472 6 = true ∧ goW P 331 95 2263683247799482079142976981168095766803252931026784745127336070951380206852097877059791277343094036831011272160757023721447520116621451409856015162047052783127040650495672425983905885942594213355987941781850543957207683003864615931860060 906 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_6_R1.H1 := by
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
  · exact ⟨_, _, he⟩
