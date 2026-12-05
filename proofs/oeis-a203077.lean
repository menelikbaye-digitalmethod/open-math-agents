import OMAStatements.S_oeis_a203077
import Mathlib

/-! Counterexample to the six-place displacement bound of OEIS A203077.
The 11,917th term is 11,925. Each finite block checks every chosen value and
every smaller unused candidate against the registered greedy recurrence. -/

namespace OMA.A203077

/-- Check that every integer in (start, start+len] divides the supplied multiple. -/
private def covers (u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, start => u % (start+1) == 0 && covers u len (start+1)

private theorem dvd_of_covers {u len start d : ℕ} (h : covers u len start = true)
    (lo : start < d) (hi : d ≤ start+len) : d ∣ u := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hd : d = start+1
    · exact hd ▸ Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega) (by omega)

private def commonMultiple : ℕ := 0x1e9e082fd34a2fa8a72d1619dbbb30280f6d0eafdbc1a425e7af66678f505dfb5221197041b0ac990bc663e03d47bb080bf0b862c2c580f25b0282fa11f4d076825287e2a43ccdaf0b07ca14be2e7a63ec0a10dbeacd1e5e617b060421768f2a12e622f2912955274e9a6989d72d4fca102ac7d961d7770f3d5616dce79367d522dc238896b7f3787cab1149bc2f06a861a9d809aa9af8d67f62cc3e7baca14dcbf0076ef5bf9f73a54706d9a26f15f28b06bf5db8e1b6a24196e5a9431128b8fcae32e3adfb5e1f6e20edad0c2443ed105964dd555d5ed5696fa74132fd6e92b04ef316e04a5238dda794e52d78b644c3115f44766b4a37fb7252d7a39771f943c6bb79e9d74c0149f612b8e6b72b06a8d962f5a76a54017535e490d86bf28c7df4a3307319e94c1fe3e6f318026baf8118a5b137c35348d6794e869af17f5c0e2cadcb655bb0737403392dc9ed34d36cc0349180c624598e452de32374063aeaabec9e2c2c9af6750e3a6026b97ab7130bdcab7ba6f943e6837e265cafab1385c492a7009efe97f6fbc842c17cb7dbe9c237552b7ed75a970bc25fffc4a1f8a91cdb81b07742965049699cb3dfa2452ce1eebf89aa561122a7276c96de622e152911b8fe49b78e38dc67dfe492b18ea63b9772e426da03e05a71344f87f71a457ff7b9012100d6159ad6f420ffb44f1f8630d923ba03dd4376a656e390af60890c121993232a48157f070a188d599af7d5efd17efe039e61af5b66974b371ab24f8c850a973aa443524470edf83b3140b5dfed5f0aea1be2f2c7e0d718d60be1ebc54818965a6bab46825638b07b66d7c836b49905e75dc3a30c234d06399d1395770f1ab495d637bbd70512ee07c658701ce3a4501d3f89c15c381e43279cfedfc872e5bd9752f4cc3a7c16e6d2aaa9c3e747fe3d34d6a358804a246a607ea0d87c0b45df968e7469f92d5d62265a9607d0624449017cbab4083eb2ae8ee19877fda4db2bbac9587b4374c9ec0bee4addefff4cfa121f9b7d238e144987685139863d83d4bbb243e44faa4cb56f7fd038638a9002ee5301b0b0f965b31bd55bc17b57c53cc1ebdcc537ff905eda3a6dcde1411900bee5402546eb87efedf2f5a137add7db249670046aabf2b3a2c289b8ae8ef548dea6ab85e072f968afa67f55a63e36656d8e34e470bffbe4d989449382c321302b13245f51c7f935916f147ff44d0e6ca39d01137d343d31dcaab038d42dcaad9efa8355bb94b9306dde2219c157639e3dd1dfa53caddb8fdc355677308eb79ceab2316c9f36ccc4c4125c4b90831a2e3ef893641f16d2e1ff9d91fad6e99bb1e8fb3e23267a5f3b62504d9b2dbcd471c9f64f8b74ded50bb859aa6f276ee221b80e44f94494c8efcaf86f5260b5a6006fb7af95cf2bb5e6cf3c2073321003e5140ff0b39545deb517ecbdaff718d36adf1c6efb9327691e98a8646c939102f833ddd6d6567645c57eabb1b33b048d804ec1e9e35793b0cca5c3f2501485571798ffa55e36508fc0646fb705b738c5921e82e09cc1a7f1249f8b5039af60a0ca88c35c53e68832f95d214c4e2c912c4b1718d6029eabec72aa5cc1381caa00580faf58d86b2634df1471a0b106278ef16cb28cf527a12081a6f6ff4d3a1f996e07271f6e08de45195b5700ca65308beb176499d29eae1a6c0591e56a0289e14b55f38e3e2a4caa09fd7ef493f459c3a1445528b269f3362cf734278fda8ec63494dffd90b3a9d65c57ef9e4d32a71add71d8a5f049859dc300a6fb06de76e2702ae0929875968498390d1a296f7adaf78665e5691304a850da4abd578a77bbcd86614aaa035799699f0ad8c39d8393bab644c0db5b9f9746940628aa6e7cb26ad579df0adb27532706411800d0243f7cf6198381de1f766fa258cc83761ac2d8bda195447dfd479b16254a887856bf6506f4b65fc8ebbd57eb80320d96f0ce35c9cbdbd2a3b6a9cce5aadaf484526b75d6b5ac31af997b4e258381b968b0f1dbd57560edd917b2c177437cb20ab59eaf1b43ca61c3e56771586d29ddc254c5bfb792449d766619df8d447615afa22addd598c322b18e7c530d88c2f9d7bb3c3a862870dfa799c0cc7507d1f9e48cf0d2aeadcf3cee60b83b0a72b3f63cb6c7660d870054cb5b80e9a83befc36eb4e9f74d7bc7bcd21efb825675d6af6a1778e10da57be6299057e2f3351c2abb87b0d6841007455aa9b3c7017ab241249c34ce1fa3eb6a932a050db2054cb1a92afab41f6d7f57aad5b7a67826d6d4f2506c19f45131c9f8e88e7febc61ffdacabf1b1d08a7aa36c24315acdf7b355e7bf8502f7ad0c3dc3ad7637f848d3401ba1a32a1f824528a13b56f0f495b4702302c68bf707c8982606c860c479698fc0d5df35ede62f70aa9486930a0d75fe59e90e4182f1f3c5abddf67aa05a2eeed72dad884f7da93b63cc71571ffbbf21756f9e2aa2cfd1503c172969f5055f30137c6e2f445797c28b10f66c4c0bddccb7195d7803a9885ae39309a9a67f23dfe7787bad95fc8a2c611e18adca078e7b0aaa928aa748c27e79a6ae68ba25a3f94b1a3e748e75ce65810a13be329cc9af6b26f6a6d3b49bec850809272ed96527d62d4bea6578fcae22e81ba1b187fde6d1b7bf719fd854a0c3604f409ef665bd6f1815302dcf83b159b3b508ea284252a1dfb9c7a94ed1f78f78afd3f723793ab78e2971ccc9f91cda2bcdc0e9bc7b9647ad7d9573464072dc722e0eb2c399cb76f852b5df9326086df4cf4b2cd15157691a737ebfd7b521f91ebdcfa812bd4b3117cec000d777d57e197d63c0f5608105432ef9b41bdc2f1d77fd4774ac201880616f79fbff36a1a0d8a5ad9daf1b6cdb87f2475268cf7a4c38074f78f124839a4ef0d7f047192560a135da078bce1dc1a6ac0d17594e5de2b9669873f88066418a41bfb67ac26f1e724b3ba7c6db1ef67cc84adee31b140f5a6e689a927feeb145c6ca474727645699d84ada595d92c463b45d11719140ed6ec13b7c16743365d151df1eac187043a34076a605d4d0b4b29102b7cf6f3c5afd971bf385c30ee7c0483e650294aaa12669cbbc22ce7625d8be4ce973186d4ce80df7b98a1607e3eb5331a4a54ab3dab00c8fc30f983808b1a5c47da80978ccf339970bdadd9a84f086702cd6072e07d7bc6ea7d8ee377383c92b527a0c7fcc195321d9a6e7c4d4e104509c4b4e28f9e62f6d125f0d182b14cd4d63f233a32d5ec01a7ac7017f26fc8e113561ebacae6324cb906d307f1ef296d6750ed2384ee0b213cd3f6e3e180719a8b02ca090a9bd750378bbbce546d3f7981dfda034b032e0a0a81aab31dbc388bf77331c5f4b9499d401b1399dc62c33eca577262ad7032dc31f3b42924ef74cbb282af5b0fcc94ee8ec140a00db01eeb131b29869d07e49bca099ccb070c23184ed4d462d7f6b9ad89daa244cf14d27e04e93bda3da5d40d9639feb232f0cd7b0ccd694c6ed8bf2da8b13b85b0fb9d1075228a9ad858bb988dede839dc8886bfac99aff79e6ebb3e80639447e0f2e641d9ae389240f73014513de4e6b2c68775105ebb0457ae9e28b2cf99e958f665a77e61e01826f41bc699089c25c34c9f1679425dc88cad483ecae73ee5c91252320313a261af0c2345dc073e805df3a890c8798eb8f14227a2068788f977030dee20e85b427e4185412bb06998b659e9e9953487e8ed79df874aec7fd7a8203b7d5205865cf3f63f3ca412e3aece51f0f7309bd08bec67f9326ef7fb5eef356f342689bca4d6c331cbcc0837b8b775cfec6b2e54f140656850e1d5813da34b9e677b75594923dc546cfca668eb989434107d1d8037a3c22b6aa412aa22417a1d8bdd98eeed5b18d9f28b15ed0229eabe20df11ab4cb19b332c5cc079cf008751b1b59a2fad5f48e0fbc28c77504470b3f357a988539bd9b6c43eb4e074b175f614c8dcc051e31914884c0ed56566a01fadab7cab683ba26d4a5b5fea00474ffda3853b63c6850f377218cc01fed06a25effae7159f31f2d16624e8d7e00eb16fab2bbe922c9be454daed550a66d32c2809e6caf57fb63e455a1d04160ce3abd1da9f16113ea2b8bd32401b3b5b71abfbdd9b1b67d16213a97e631aefa9fd8f73f4dcfe15002444e2fd30a490ac5d985907c581fa69005d58c41216448fc478376d1a9745f8dcb8a2653b5b95e45922badbdf281e060921110c75320d41f747a48a3fd03f83fedcb969032d571d35b0479d262748cc8c0333ee13352774cbf75c590490f89e6e5de0a60cc813ed07bcca777a692d63adfd0fcbc361f71b8b68e99feb9c000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem covered : covers commonMultiple 17000 0 = true := by decide +kernel

private def smallMultiple : ℕ := 1749342047920660916901891145781670987072592322134428432000

private theorem smallCovered : covers smallMultiple 131 0 = true := by decide +kernel

private theorem prime_of_small_gcd {n : ℕ}
    (h : 2 ≤ n ∧ n < 132*132 ∧ n.gcd smallMultiple = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hdn hdv
  have hdk := Nat.sqrt_lt.mpr h.2.1
  have hu : d ∣ smallMultiple := dvd_of_covers smallCovered (by omega) (by omega)
  have hdiv := Nat.dvd_gcd hdv hu
  rw [h.2.2] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

/-- A proper common divisor proves compositeness. A gcd of one rules out every
possible small factor in the covered range. The fallback makes the test exact for all inputs. -/
def fastPrime (n : ℕ) : Bool :=
  let g := n.gcd commonMultiple
  if 1 < g ∧ g < n then false
  else if 2 ≤ n ∧ n < 17001 * 17001 ∧ g = 1 then true
  else if 2 ≤ n ∧ n < 132*132 ∧ n.gcd smallMultiple = 1 then true
  else decide n.Prime

theorem fastPrime_iff {n : ℕ} : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  dsimp only
  split
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n commonMultiple) with e | e <;> omega
  · split
    · rename_i h
      simp only [true_iff]
      refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
      intro d hd hdn hdv
      have hdk := Nat.sqrt_lt.mpr h.2.1
      have hu : d ∣ commonMultiple := dvd_of_covers covered (by omega) (by omega)
      have hdiv := Nat.dvd_gcd hdv hu
      rw [h.2.2] at hdiv
      have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
      omega
    · split
      · rename_i hs
        simpa using prime_of_small_gcd hs
      · simp

theorem fastPrime_false_iff {n : ℕ} : fastPrime n = false ↔ ¬ n.Prime := by
  rw [← fastPrime_iff, Bool.eq_false_iff]

open OMA.S_oeis_a203077

def valid (p x : Nat) : Bool :=
  let n := sumSquares p x
  n % 2 == 1 && decide (2 ≤ n) && !fastPrime n

theorem valid_iff (p x : Nat) : valid p x = true ↔ OddComposite (sumSquares p x) := by
  let n := sumSquares p x
  change (n % 2 == 1 && decide (2 ≤ n) && !fastPrime n) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', fastPrime_false_iff]
  constructor
  · rintro ⟨⟨odd,lo⟩,np⟩
    obtain ⟨u, ⟨v, eqn⟩, hu, lt⟩ := (Nat.not_prime_iff_exists_dvd_lt lo).mp np
    refine ⟨odd,u,v,hu,?_,eqn⟩
    by_contra! hv
    interval_cases v <;> simp_all
  · rintro ⟨odd,u,v,hu,hv,eqn⟩
    change n = u*v at eqn
    change n % 2 = 1 at odd
    rw [eqn]
    exact ⟨⟨by simpa [eqn] using odd, by nlinarith⟩,Nat.not_prime_mul (by omega) (by omega)⟩

end OMA.A203077

namespace OMA.A203077

open OMA.S_oeis_a203077

structure State where
  last : Nat
  low : Nat
  rest : List Nat
  deriving DecidableEq

def Used (s : State) (k : Nat) : Prop := (0 < k ∧ k ≤ s.low) ∨ k ∈ s.rest

def usedB (s : State) (k : Nat) : Bool :=
  (0 < k && k ≤ s.low) || s.rest.contains k

theorem usedB_iff (s : State) (k : Nat) : usedB s k = true ↔ Used s k := by
  simp [usedB,Used]

def advance (s : State) (x : Nat) : State :=
  let ys := x :: s.rest
  if s.low+1 ∈ ys then ⟨x,s.low+1,ys.filter (· != s.low+1)⟩ else ⟨x,s.low,ys⟩

theorem advance_last (s : State) (x : Nat) : (advance s x).last = x := by
  by_cases h : s.low+1 ∈ x::s.rest <;> simp [advance,h]

theorem advance_used (s : State) (x k : Nat) : Used (advance s x) k ↔ Used s k ∨ k=x := by
  by_cases present : s.low+1 ∈ x::s.rest
  · have has := List.mem_cons.mp present
    by_cases eq : k=s.low+1
    · subst k
      simp [advance,present,Used]
      tauto
    · have bound : k ≤ s.low+1 ↔ k ≤ s.low := by omega
      simp [advance,present,Used,eq,bound]
      tauto
  · simp [advance,present,Used]
    tauto

def start : State := ⟨1,1,[]⟩

theorem firstPrefix : Prefix 1 start.last (Used start) := by
  have same : Used start = fun k => k=1 := by
    funext k
    apply propext
    simp [Used,start]
    omega
  rw [same]
  exact Prefix.first

def admissible (test : Nat → Nat → Bool) (s : State) (x : Nat) : Bool :=
  0 < x && !usedB s x && test s.last x &&
    (List.range (x-(s.low+1))).all (fun i =>
      let k := s.low+1+i
      usedB s k || !test s.last k)

theorem addPrefix {test : Nat → Nat → Bool}
    (good : ∀ p x, test p x = true ↔ OddComposite (sumSquares p x))
    {n x : Nat} {s : State} (hs : Prefix n s.last (Used s))
    (pass : admissible test s x = true) :
    Prefix (n+1) (advance s x).last (Used (advance s x)) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨pos,unused⟩,ok⟩,minimal⟩ := pass
  have mk := Prefix.step hs pos
    (fun h => by have := (usedB_iff s x).mpr h; simp_all) ((good _ _).mp ok)
  have step : Prefix (n+1) x (fun k => Used s k ∨ k=x) := by
    apply mk
    intro k hk hlt hnu hcomp
    have above : s.low < k := by
      by_contra! le
      exact hnu (Or.inl ⟨hk,le⟩)
    have mem : k-(s.low+1) ∈ List.range (x-(s.low+1)) := List.mem_range.mpr (by omega)
    have selected := List.all_eq_true.mp minimal _ mem
    have key : s.low+1+(k-(s.low+1))=k := by omega
    simp only [key,Bool.or_eq_true,Bool.not_eq_true'] at selected
    rcases selected with hu | hn
    · exact hnu ((usedB_iff s k).mp hu)
    · have := (good s.last k).mpr hcomp
      simp_all
  have ext : Used (advance s x) = fun k => Used s k ∨ k=x :=
    funext (fun k => propext (advance_used s x k))
  rwa [advance_last,ext]

def walk (test : Nat → Nat → Bool) (s : State) : List Nat → Option State
  | [] => some s
  | x::xs => if admissible test s x then walk test (advance s x) xs else none

theorem walkPrefix {test : Nat → Nat → Bool}
    (good : ∀ p x, test p x = true ↔ OddComposite (sumSquares p x))
    {n : Nat} {s t : State} (xs : List Nat) (hs : Prefix n s.last (Used s))
    (trace : walk test s xs = some t) : Prefix (n+xs.length) t.last (Used t) := by
  induction xs generalizing n s with
  | nil =>
    have eq : s=t := Option.some.inj trace
    subst t
    simpa using hs
  | cons x xs ih =>
    by_cases pass : admissible test s x = true
    · have h := ih (addPrefix good hs pass) (by simpa [walk,pass] using trace)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · simp [walk,pass] at trace

end OMA.A203077

namespace OMA.A203077
open OMA.S_oeis_a203077

def factorB (p x d : Nat) : Bool :=
  let n := sumSquares p x
  n%2 == 1 && 2≤d && d<n && n%d == 0

theorem factor_sound {p x d : Nat} (pass : factorB p x d = true) :
    OddComposite (sumSquares p x) := by
  obtain ⟨⟨⟨odd,lo⟩,hi⟩,dvd⟩ := by simpa [factorB] using pass
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero dvd
  refine ⟨odd,d,v,lo,?_,hv⟩
  by_contra! small
  interval_cases v <;> simp_all

def withWitness (s : State) (x d : Nat) : Bool :=
  0<x && !usedB s x && factorB s.last x d &&
    (List.range (x-(s.low+1))).all (fun i =>
      let k := s.low+1+i
      usedB s k || !valid s.last k)

theorem witness_admissible {s : State} {x d : Nat} (h : withWitness s x d = true) :
    admissible valid s x = true := by
  simp only [withWitness,Bool.and_eq_true] at h
  exact (by
    simp only [admissible,Bool.and_eq_true]
    exact ⟨⟨h.1.1,(valid_iff _ _).mpr (factor_sound h.1.2)⟩,h.2⟩)

def walkWitness (s : State) : List (Nat × Nat) → Option State
  | [] => some s
  | (x,d)::xs => if withWitness s x d then walkWitness (advance s x) xs else none

theorem witnessPrefix {n : Nat} {s t : State} (xs : List (Nat × Nat))
    (hs : Prefix n s.last (Used s)) (trace : walkWitness s xs = some t) :
    Prefix (n+xs.length) t.last (Used t) := by
  induction xs generalizing n s with
  | nil =>
    have eq : s=t := Option.some.inj trace
    subst t
    simpa using hs
  | cons xd xs ih =>
    obtain ⟨x,d⟩ := xd
    by_cases pass : withWitness s x d = true
    · have h := ih (addPrefix valid_iff hs (witness_admissible pass))
        (by simpa [walkWitness,pass] using trace)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · simp [walkWitness,pass] at trace

end OMA.A203077

namespace OMA.A203077.Trace
open OMA.S_oeis_a203077

private def s65 : State := ⟨67,59,[67,66,61,62,63,60]⟩
private def xs65 : List (Nat × Nat) := [(8,5),(9,5),(2,5),(11,5),(10,13),(5,5),(12,13),(3,3),(4,5),(7,5),(6,5),(13,5),(14,5),(17,5),(16,5),(15,13),(18,3),(19,5),(22,5),(21,5),(20,29),(25,5),(30,5),(27,3),(24,3),(23,5),(26,5),(29,37),(28,5),(31,5),(32,5),(35,13),(38,17),(33,17),(34,5),(37,5),(36,5),(39,3),(42,3),(41,5),(40,17),(45,5),(44,17),(43,5),(46,5),(47,5),(50,17),(49,13),(48,5),(51,3),(52,5),(53,37),(54,5),(55,13),(56,61),(57,5),(58,17),(59,5),(60,73),(63,3),(62,13),(61,5),(66,41),(67,5)]
set_option maxRecDepth 40000 in
private def cert65 : PLift (walkWitness start xs65 = some s65) :=
  ⟨by decide +kernel⟩
private theorem p65 : Prefix 65 s65.last (Used s65) :=
  witnessPrefix (n:=1) (s:=start) xs65 firstPrefix cert65.down

private def s129 : State := ⟨135,123,[135,130,125,126,124,129]⟩
private def xs129 : List (Nat × Nat) := [(64,5),(65,53),(70,5),(73,53),(68,37),(69,5),(72,3),(71,5),(74,13),(75,17),(76,13),(77,5),(78,41),(79,5),(82,5),(81,5),(80,13),(83,97),(84,5),(87,3),(86,5),(89,17),(88,5),(91,5),(92,5),(85,29),(90,5),(93,3),(94,5),(95,53),(96,17),(97,5),(100,13),(103,37),(98,17),(99,5),(102,3),(101,5),(106,13),(105,113),(108,3),(107,29),(104,5),(111,17),(112,5),(109,5),(116,13),(113,5),(110,13),(115,5),(114,13),(117,3),(118,53),(119,5),(120,13),(121,113),(122,5),(129,5),(124,101),(123,5),(126,3),(125,17),(130,5),(135,5)]
set_option maxRecDepth 40000 in
private def cert129 : PLift (walkWitness s65 xs129 = some s129) :=
  ⟨by decide +kernel⟩
private theorem p129 : Prefix 129 s129.last (Used s129) :=
  witnessPrefix (n:=65) (s:=s65) xs129 p65 cert129.down

private def s193 : State := ⟨193,187,[193,190,191,192,189,188]⟩
private def xs193 : List (Nat × Nat) := [(128,53),(127,13),(132,13),(131,5),(136,181),(133,5),(134,5),(137,5),(140,17),(141,13),(138,3),(139,5),(142,5),(143,17),(144,5),(147,3),(146,5),(145,13),(150,5),(151,89),(148,5),(149,5),(152,5),(153,193),(154,5),(157,5),(156,5),(155,137),(160,5),(159,17),(158,5),(161,5),(162,5),(165,3),(166,29),(163,5),(164,5),(167,5),(170,109),(169,37),(168,5),(171,3),(172,5),(179,5),(174,101),(173,5),(176,5),(175,229),(178,13),(177,61),(180,3),(181,17),(182,5),(183,29),(184,5),(185,13),(188,73),(189,5),(186,3),(187,5),(192,29),(191,5),(190,181),(193,41)]
set_option maxRecDepth 40000 in
private def cert193 : PLift (walkWitness s129 xs193 = some s193) :=
  ⟨by decide +kernel⟩
private theorem p193 : Prefix 193 s193.last (Used s193) :=
  witnessPrefix (n:=129) (s:=s129) xs193 p129 cert193.down

private def s257 : State := ⟨257,251,[257,256,255,254,253,252]⟩
private def xs257 : List (Nat × Nat) := [(194,5),(195,29),(198,3),(197,13),(196,5),(201,269),(200,37),(203,17),(204,5),(199,241),(202,5),(205,113),(206,13),(207,5),(210,3),(209,41),(208,5),(211,5),(212,5),(215,13),(214,17),(213,5),(216,3),(217,5),(220,17),(219,173),(218,5),(221,5),(222,5),(225,3),(228,3),(223,37),(224,5),(227,5),(226,5),(229,61),(232,5),(231,5),(234,3),(233,5),(230,37),(235,5),(240,5),(237,3),(236,5),(239,101),(238,5),(241,5),(242,5),(243,337),(244,5),(245,13),(246,149),(247,5),(248,101),(249,5),(250,13),(251,41),(252,5),(253,29),(254,5),(255,281),(256,137),(257,5)]
set_option maxRecDepth 40000 in
private def cert257 : PLift (walkWitness s193 xs257 = some s257) :=
  ⟨by decide +kernel⟩
private theorem p257 : Prefix 257 s257.last (Used s257) :=
  witnessPrefix (n:=193) (s:=s193) xs257 p193 cert257.down

private def s321 : State := ⟨321,315,[321,322,319,316,317,318]⟩
private def xs321 : List (Nat × Nat) := [(258,13),(259,5),(262,5),(261,5),(264,3),(263,5),(266,5),(265,17),(260,5),(269,17),(268,5),(271,5),(270,13),(267,3),(272,53),(275,41),(274,37),(273,5),(276,3),(277,5),(278,233),(279,5),(282,3),(281,5),(280,37),(285,5),(288,3),(283,13),(284,5),(287,5),(286,5),(291,277),(292,5),(289,5),(296,53),(293,5),(290,13),(295,5),(294,89),(297,3),(300,3),(299,17),(298,5),(301,5),(302,5),(303,197),(304,5),(307,5),(306,5),(305,73),(308,13),(309,5),(310,13),(311,29),(312,5),(313,17),(314,5),(315,13),(318,3),(317,37),(316,5),(319,13),(322,5),(321,5)]
set_option maxRecDepth 40000 in
private def cert321 : PLift (walkWitness s257 xs321 = some s321) :=
  ⟨by decide +kernel⟩
private theorem p321 : Prefix 321 s321.last (Used s321) :=
  witnessPrefix (n:=257) (s:=s257) xs321 p257 cert321.down

private def s385 : State := ⟨385,379,[385,384,383,382,381,380]⟩
private def xs385 : List (Nat × Nat) := [(324,3),(323,5),(320,61),(325,5),(326,313),(327,5),(328,13),(329,5),(330,17),(333,3),(332,41),(331,5),(334,13),(337,5),(336,5),(335,13),(338,53),(339,5),(340,29),(341,13),(342,5),(345,3),(346,193),(343,5),(344,5),(347,5),(350,449),(351,17),(348,3),(349,5),(352,5),(353,181),(354,5),(355,37),(358,13),(359,5),(360,53),(357,3),(356,5),(361,17),(362,5),(363,269),(364,5),(365,41),(366,397),(367,5),(368,17),(369,5),(372,3),(371,5),(370,293),(373,13),(374,5),(375,13),(378,3),(377,257),(376,5),(379,421),(380,13),(381,17),(382,5),(383,53),(384,5),(385,17)]
set_option maxRecDepth 40000 in
private def cert385 : PLift (walkWitness s321 xs385 = some s385) :=
  ⟨by decide +kernel⟩
private theorem p385 : Prefix 385 s385.last (Used s385) :=
  witnessPrefix (n:=321) (s:=s321) xs385 p321 cert385.down

private def s449 : State := ⟨449,443,[449,448,447,446,444,445]⟩
private def xs449 : List (Nat × Nat) := [(386,29),(387,5),(388,13),(389,5),(392,5),(391,5),(396,61),(393,3),(390,3),(395,5),(394,149),(397,5),(398,17),(399,5),(402,3),(401,5),(400,13),(405,5),(404,229),(403,5),(406,5),(407,5),(410,13),(415,5),(408,13),(409,5),(412,5),(411,5),(414,3),(413,5),(416,5),(417,5),(418,89),(419,5),(420,109),(423,3),(422,37),(421,5),(424,17),(425,73),(426,97),(427,5),(432,13),(429,3),(428,5),(431,5),(438,5),(435,3),(430,5),(433,29),(434,5),(437,5),(436,5),(439,41),(440,13),(445,5),(442,61),(441,5),(444,3),(443,5),(446,5),(447,5),(448,97),(449,5)]
set_option maxRecDepth 40000 in
private def cert449 : PLift (walkWitness s385 xs449 = some s449) :=
  ⟨by decide +kernel⟩
private theorem p449 : Prefix 449 s449.last (Used s449) :=
  witnessPrefix (n:=385) (s:=s385) xs449 p385 cert449.down

private def s513 : State := ⟨515,507,[515,512,511,510,509,508]⟩
private def xs513 : List (Nat × Nat) := [(450,101),(453,3),(452,13),(451,5),(458,5),(455,17),(456,29),(457,5),(454,5),(463,5),(460,17),(459,37),(462,3),(461,5),(464,13),(467,5),(466,5),(465,13),(468,3),(469,5),(470,17),(471,13),(472,5),(473,29),(474,5),(477,3),(476,5),(479,593),(478,5),(481,5),(480,409),(475,5),(482,37),(483,17),(484,5),(485,29),(486,197),(487,5),(488,41),(489,5),(492,3),(491,5),(494,137),(493,5),(490,397),(495,5),(498,3),(497,73),(496,5),(503,5),(500,13),(499,17),(502,5),(501,5),(504,3),(505,13),(508,241),(507,373),(506,5),(509,17),(510,13),(511,233),(512,5),(515,197)]
set_option maxRecDepth 40000 in
private def cert513 : PLift (walkWitness s449 xs513 = some s513) :=
  ⟨by decide +kernel⟩
private theorem p513 : Prefix 513 s513.last (Used s513) :=
  witnessPrefix (n:=449) (s:=s449) xs513 p449 cert513.down

private def s577 : State := ⟨579,571,[579,578,575,574,573,572]⟩
private def xs577 : List (Nat × Nat) := [(520,5),(513,149),(514,5),(517,5),(516,5),(519,3),(518,5),(521,5),(522,5),(523,13),(524,5),(525,73),(528,3),(529,5),(526,13),(527,5),(534,5),(531,3),(530,13),(535,5),(536,13),(533,5),(532,317),(537,53),(538,17),(539,5),(540,37),(543,3),(542,29),(541,5),(544,113),(545,97),(548,17),(549,5),(546,3),(547,5),(550,53),(551,17),(552,5),(553,181),(554,5),(555,17),(558,3),(557,113),(556,5),(561,13),(560,101),(559,29),(562,5),(565,17),(566,173),(563,5),(564,5),(567,3),(568,17),(569,5),(570,13),(571,37),(572,5),(573,113),(574,5),(575,13),(578,29),(579,5)]
set_option maxRecDepth 40000 in
private def cert577 : PLift (walkWitness s513 xs577 = some s577) :=
  ⟨by decide +kernel⟩
private theorem p577 : Prefix 577 s577.last (Used s577) :=
  witnessPrefix (n:=513) (s:=s513) xs577 p513 cert577.down

private def s641 : State := ⟨641,635,[641,638,639,640,636,637]⟩
private def xs641 : List (Nat × Nat) := [(576,3),(577,5),(582,17),(581,5),(584,37),(583,5),(586,5),(587,5),(580,17),(585,5),(588,3),(589,5),(592,5),(591,5),(594,3),(593,5),(590,157),(595,5),(596,13),(597,5),(598,73),(599,5),(602,5),(601,5),(600,13),(603,3),(604,5),(605,61),(606,17),(607,5),(608,37),(609,5),(612,3),(611,5),(610,41),(615,5),(614,773),(613,5),(616,5),(617,5),(618,29),(619,5),(620,41),(623,317),(622,17),(621,5),(624,3),(625,53),(628,17),(629,5),(630,29),(627,3),(626,5),(631,829),(632,5),(637,353),(634,5),(633,5),(636,3),(635,17),(640,5),(639,13),(638,5),(641,5)]
set_option maxRecDepth 40000 in
private def cert641 : PLift (walkWitness s577 xs641 = some s641) :=
  ⟨by decide +kernel⟩
private theorem p641 : Prefix 641 s641.last (Used s641) :=
  witnessPrefix (n:=577) (s:=s577) xs641 p577 cert641.down

private def s705 : State := ⟨703,699,[703,704,705,702,701,700]⟩
private def xs705 : List (Nat × Nat) := [(642,5),(645,3),(644,37),(643,5),(646,5),(647,5),(648,13),(649,5),(652,5),(651,5),(650,37),(655,5),(654,233),(653,5),(656,5),(657,5),(660,3),(659,509),(658,5),(661,5),(662,5),(663,277),(664,5),(667,5),(666,5),(665,13),(668,257),(669,5),(670,17),(671,73),(672,5),(675,3),(676,29),(673,5),(674,5),(677,5),(678,53),(679,5),(682,5),(681,5),(684,3),(683,5),(680,13),(685,5),(686,113),(687,5),(688,29),(689,5),(690,797),(691,17),(692,5),(693,41),(694,5),(697,5),(696,5),(699,3),(698,5),(695,13),(700,5),(701,53),(702,5),(705,3),(704,13),(703,5)]
set_option maxRecDepth 40000 in
private def cert705 : PLift (walkWitness s641 xs705 = some s705) :=
  ⟨by decide +kernel⟩
private theorem p705 : Prefix 705 s705.last (Used s705) :=
  witnessPrefix (n:=641) (s:=s641) xs705 p641 cert705.down

private def s769 : State := ⟨767,763,[767,766,769,768,765,764]⟩
private def xs769 : List (Nat × Nat) := [(706,5),(707,5),(708,17),(709,5),(712,5),(711,5),(714,3),(713,5),(710,17),(715,5),(716,461),(717,5),(718,13),(719,5),(722,5),(721,5),(720,17),(723,3),(724,5),(725,17),(726,13),(727,5),(728,653),(729,5),(732,3),(731,5),(730,13),(735,5),(736,317),(733,5),(734,5),(737,5),(738,17),(739,5),(740,89),(741,229),(742,5),(743,41),(744,5),(747,3),(746,5),(745,29),(748,13),(749,5),(752,5),(751,5),(754,181),(753,5),(750,3),(755,5),(756,37),(757,5),(762,61),(759,3),(758,5),(761,5),(764,17),(763,5),(760,13),(765,5),(768,3),(769,5),(766,17),(767,5)]
set_option maxRecDepth 40000 in
private def cert769 : PLift (walkWitness s705 xs769 = some s769) :=
  ⟨by decide +kernel⟩
private theorem p769 : Prefix 769 s769.last (Used s769) :=
  witnessPrefix (n:=705) (s:=s705) xs769 p705 cert769.down

private def s833 : State := ⟨831,827,[831,832,833,830,829,828]⟩
private def xs833 : List (Nat × Nat) := [(770,113),(775,5),(774,29),(771,3),(772,5),(777,509),(776,5),(773,5),(780,17),(779,109),(778,5),(781,5),(782,5),(783,13),(784,5),(787,5),(786,5),(785,541),(788,29),(789,5),(790,73),(791,13),(792,5),(793,17),(794,5),(797,5),(796,5),(795,13),(798,3),(799,5),(802,5),(801,5),(800,757),(803,17),(804,5),(805,349),(806,17),(807,5),(810,3),(809,17),(808,5),(811,5),(812,5),(813,193),(814,5),(817,5),(816,5),(815,41),(818,1129),(819,5),(822,3),(821,5),(820,29),(823,157),(824,5),(825,41),(826,397),(827,5),(828,421),(829,5),(830,13),(833,173),(832,29),(831,5)]
set_option maxRecDepth 40000 in
private def cert833 : PLift (walkWitness s769 xs833 = some s833) :=
  ⟨by decide +kernel⟩
private theorem p833 : Prefix 833 s833.last (Used s833) :=
  witnessPrefix (n:=769) (s:=s769) xs833 p769 cert833.down

private def s897 : State := ⟨897,891,[897,896,895,894,893,892]⟩
private def xs897 : List (Nat × Nat) := [(834,3),(835,13),(836,37),(837,5),(838,541),(839,5),(840,17),(841,137),(842,5),(843,13),(844,5),(847,5),(846,5),(849,3),(848,5),(851,5),(852,5),(845,37),(850,5),(855,5),(856,13),(853,5),(854,5),(857,5),(862,257),(859,5),(858,5),(861,3),(860,13),(865,5),(864,449),(863,5),(866,5),(867,5),(868,509),(869,5),(870,281),(873,3),(872,37),(871,5),(876,853),(875,241),(878,13),(877,17),(874,5),(879,313),(880,197),(881,373),(882,5),(885,3),(884,641),(883,5),(886,5),(887,5),(888,233),(889,5),(890,53),(891,17),(892,5),(893,941),(894,5),(895,13),(896,181),(897,5)]
set_option maxRecDepth 40000 in
private def cert897 : PLift (walkWitness s833 xs897 = some s897) :=
  ⟨by decide +kernel⟩
private theorem p897 : Prefix 897 s897.last (Used s897) :=
  witnessPrefix (n:=833) (s:=s833) xs897 p833 cert897.down

private def s961 : State := ⟨961,955,[961,958,959,960,957,956]⟩
private def xs961 : List (Nat × Nat) := [(898,41),(899,5),(900,13),(901,269),(902,5),(905,17),(904,797),(903,5),(906,3),(907,5),(908,13),(909,5),(910,37),(911,97),(912,5),(913,13),(914,5),(915,181),(918,3),(917,89),(916,5),(919,13),(920,29),(921,13),(922,5),(925,257),(924,17),(923,5),(926,5),(927,5),(930,3),(931,1229),(928,5),(929,5),(932,5),(933,97),(934,5),(937,5),(936,5),(935,73),(938,733),(939,5),(940,277),(941,37),(942,5),(943,53),(944,5),(945,1069),(946,17),(947,5),(948,41),(949,5),(952,5),(951,5),(954,3),(953,5),(956,5),(955,433),(950,5),(957,13),(960,3),(959,13),(958,5),(961,5)]
set_option maxRecDepth 40000 in
private def cert961 : PLift (walkWitness s897 xs961 = some s961) :=
  ⟨by decide +kernel⟩
private theorem p961 : Prefix 961 s961.last (Used s961) :=
  witnessPrefix (n:=897) (s:=s897) xs961 p897 cert961.down

private def s1025 : State := ⟨1025,1019,[1025,1024,1023,1022,1021,1020]⟩
private def xs1025 : List (Nat × Nat) := [(962,5),(963,17),(964,5),(965,13),(966,29),(967,5),(974,5),(971,53),(968,5),(969,5),(970,229),(973,17),(972,13),(975,3),(976,17),(977,5),(978,13),(979,5),(980,17),(981,673),(982,5),(983,269),(984,5),(985,373),(986,13),(987,5),(988,1361),(989,5),(990,941),(991,13),(992,5),(993,17),(994,5),(995,29),(996,53),(997,5),(998,109),(999,5),(1000,277),(1005,5),(1002,3),(1001,5),(1006,61),(1003,5),(1004,5),(1007,5),(1008,97),(1009,5),(1010,17),(1013,29),(1012,401),(1011,5),(1014,3),(1015,37),(1016,709),(1017,5),(1020,3),(1019,853),(1018,5),(1021,5),(1022,5),(1023,617),(1024,5),(1025,13)]
set_option maxRecDepth 40000 in
private def cert1025 : PLift (walkWitness s961 xs1025 = some s1025) :=
  ⟨by decide +kernel⟩
private theorem p1025 : Prefix 1025 s1025.last (Used s1025) :=
  witnessPrefix (n:=961) (s:=s961) xs1025 p961 cert1025.down

private def s1089 : State := ⟨1087,1083,[1087,1086,1089,1088,1085,1084]⟩
private def xs1089 : List (Nat × Nat) := [(1028,37),(1029,5),(1026,3),(1027,5),(1032,829),(1031,5),(1030,17),(1033,233),(1034,5),(1035,157),(1036,29),(1037,5),(1038,13),(1039,5),(1042,5),(1041,5),(1040,89),(1043,53),(1044,5),(1045,661),(1050,5),(1047,3),(1046,5),(1049,13),(1048,5),(1051,5),(1052,5),(1053,29),(1054,5),(1055,809),(1056,13),(1057,5),(1058,37),(1059,5),(1060,1181),(1061,17),(1062,5),(1065,3),(1064,17),(1063,5),(1066,5),(1067,5),(1070,17),(1071,41),(1068,3),(1069,5),(1072,5),(1075,13),(1074,881),(1073,5),(1076,5),(1077,5),(1078,17),(1079,5),(1082,5),(1081,5),(1084,37),(1083,5),(1080,3),(1085,5),(1088,13),(1089,5),(1086,3),(1087,5)]
set_option maxRecDepth 40000 in
private def cert1089 : PLift (walkWitness s1025 xs1089 = some s1089) :=
  ⟨by decide +kernel⟩
private theorem p1089 : Prefix 1089 s1089.last (Used s1089) :=
  witnessPrefix (n:=1025) (s:=s1025) xs1089 p1025 cert1089.down

private def s1153 : State := ⟨1153,1147,[1153,1152,1151,1150,1149,1148]⟩
private def xs1153 : List (Nat × Nat) := [(1090,373),(1091,197),(1092,5),(1093,61),(1094,5),(1095,13),(1096,89),(1097,5),(1098,281),(1099,5),(1102,5),(1101,5),(1104,3),(1103,5),(1106,5),(1105,337),(1100,5),(1107,29),(1108,13),(1109,5),(1110,389),(1111,29),(1112,5),(1113,1061),(1114,5),(1115,137),(1116,13),(1117,5),(1118,193),(1119,5),(1122,3),(1121,5),(1120,13),(1125,5),(1124,53),(1123,5),(1126,5),(1127,5),(1132,41),(1129,5),(1128,5),(1131,3),(1134,3),(1133,5),(1130,53),(1135,5),(1138,13),(1137,113),(1136,5),(1139,37),(1140,29),(1143,3),(1144,5),(1141,61),(1142,5),(1147,13),(1146,5),(1145,17),(1148,101),(1149,5),(1150,17),(1151,281),(1152,5),(1153,41)]
set_option maxRecDepth 40000 in
private def cert1153 : PLift (walkWitness s1089 xs1153 = some s1153) :=
  ⟨by decide +kernel⟩
private theorem p1153 : Prefix 1153 s1153.last (Used s1153) :=
  witnessPrefix (n:=1089) (s:=s1089) xs1153 p1089 cert1153.down

private def s1217 : State := ⟨1217,1211,[1217,1216,1213,1214,1215,1212]⟩
private def xs1217 : List (Nat × Nat) := [(1154,5),(1155,13),(1156,409),(1157,5),(1160,17),(1159,13),(1158,5),(1161,3),(1162,5),(1163,17),(1164,5),(1165,61),(1170,5),(1167,3),(1166,5),(1169,857),(1168,5),(1171,5),(1172,5),(1173,13),(1174,5),(1177,5),(1176,5),(1179,3),(1178,5),(1175,101),(1180,5),(1181,13),(1182,5),(1183,109),(1184,5),(1185,41),(1186,13),(1187,5),(1190,13),(1195,5),(1188,13),(1189,5),(1192,5),(1191,5),(1194,3),(1193,5),(1196,5),(1197,5),(1198,29),(1199,5),(1200,37),(1201,17),(1202,5),(1205,13),(1204,1453),(1203,5),(1206,3),(1207,5),(1208,53),(1209,5),(1210,29),(1211,1033),(1212,5),(1215,3),(1214,61),(1213,5),(1216,5),(1217,5)]
set_option maxRecDepth 40000 in
private def cert1217 : PLift (walkWitness s1153 xs1217 = some s1217) :=
  ⟨by decide +kernel⟩
private theorem p1217 : Prefix 1217 s1217.last (Used s1217) :=
  witnessPrefix (n:=1153) (s:=s1153) xs1217 p1153 cert1217.down

private def s1281 : State := ⟨1283,1275,[1283,1280,1279,1278,1277,1276]⟩
private def xs1281 : List (Nat × Nat) := [(1218,17),(1219,5),(1220,13),(1221,1277),(1222,5),(1223,397),(1224,5),(1225,13),(1226,41),(1227,5),(1228,73),(1229,5),(1232,5),(1231,5),(1230,17),(1233,3),(1234,5),(1235,17),(1236,113),(1237,5),(1238,13),(1239,5),(1240,313),(1245,5),(1242,3),(1241,5),(1244,13),(1243,5),(1246,5),(1247,5),(1248,17),(1249,5),(1250,293),(1251,13),(1252,5),(1255,13),(1254,73),(1253,5),(1256,5),(1257,5),(1258,101),(1259,5),(1262,5),(1261,5),(1260,53),(1263,3),(1264,5),(1265,17),(1266,1657),(1267,5),(1268,29),(1269,5),(1272,3),(1271,5),(1274,17),(1273,5),(1270,797),(1275,5),(1276,41),(1277,5),(1278,421),(1279,5),(1280,37),(1283,13)]
set_option maxRecDepth 40000 in
private def cert1281 : PLift (walkWitness s1217 xs1281 = some s1281) :=
  ⟨by decide +kernel⟩
private theorem p1281 : Prefix 1281 s1281.last (Used s1281) :=
  witnessPrefix (n:=1217) (s:=s1217) xs1281 p1217 cert1281.down

private def s1345 : State := ⟨1345,1339,[1345,1344,1341,1342,1343,1340]⟩
private def xs1345 : List (Nat × Nat) := [(1284,5),(1281,3),(1282,5),(1287,433),(1286,5),(1285,17),(1290,5),(1289,13),(1288,5),(1291,5),(1292,5),(1295,569),(1300,5),(1293,373),(1294,5),(1297,5),(1296,5),(1299,3),(1298,5),(1301,5),(1302,5),(1303,13),(1304,5),(1307,5),(1306,5),(1309,13),(1308,5),(1305,3),(1310,5),(1311,13),(1312,5),(1313,1801),(1314,5),(1317,3),(1316,5),(1315,13),(1320,5),(1319,17),(1318,5),(1321,5),(1322,5),(1325,17),(1324,109),(1323,5),(1326,3),(1327,5),(1328,73),(1329,5),(1332,3),(1331,5),(1334,149),(1333,5),(1330,13),(1335,5),(1338,3),(1337,173),(1336,5),(1339,29),(1340,977),(1343,37),(1342,29),(1341,5),(1344,3),(1345,1021)]
set_option maxRecDepth 40000 in
private def cert1345 : PLift (walkWitness s1281 xs1345 = some s1345) :=
  ⟨by decide +kernel⟩
private theorem p1345 : Prefix 1345 s1345.last (Used s1345) :=
  witnessPrefix (n:=1281) (s:=s1281) xs1345 p1281 cert1345.down

private def s1409 : State := ⟨1413,1403,[1413,1410,1407,1406,1405,1404]⟩
private def xs1409 : List (Nat × Nat) := [(1348,13),(1347,37),(1346,5),(1351,397),(1352,5),(1349,5),(1350,13),(1353,3),(1354,5),(1355,13),(1358,269),(1357,41),(1356,5),(1359,3),(1362,3),(1361,5),(1360,1049),(1365,5),(1368,3),(1363,13),(1364,5),(1367,5),(1366,5),(1369,109),(1370,317),(1371,17),(1372,5),(1373,809),(1374,5),(1375,1093),(1376,13),(1377,5),(1380,3),(1379,569),(1378,5),(1381,5),(1382,5),(1385,13),(1384,37),(1383,5),(1386,3),(1387,5),(1388,17),(1389,5),(1390,41),(1391,37),(1392,5),(1395,3),(1396,97),(1393,5),(1394,5),(1397,5),(1398,61),(1399,5),(1402,5),(1401,5),(1400,17),(1403,337),(1404,5),(1405,17),(1406,257),(1407,5),(1410,3),(1413,3)]
set_option maxRecDepth 40000 in
private def cert1409 : PLift (walkWitness s1345 xs1409 = some s1409) :=
  ⟨by decide +kernel⟩
private theorem p1409 : Prefix 1409 s1409.last (Used s1409) :=
  witnessPrefix (n:=1345) (s:=s1345) xs1409 p1345 cert1409.down

private def s1473 : State := ⟨1473,1467,[1473,1472,1471,1468,1469,1470]⟩
private def xs1473 : List (Nat × Nat) := [(1408,617),(1409,5),(1412,5),(1411,5),(1414,53),(1415,13),(1420,5),(1419,13),(1416,3),(1417,5),(1418,17),(1421,5),(1422,5),(1425,3),(1426,457),(1423,5),(1424,5),(1427,5),(1428,13),(1429,5),(1430,29),(1431,41),(1432,5),(1433,13),(1434,5),(1435,17),(1440,5),(1437,3),(1436,5),(1439,13),(1438,5),(1441,5),(1442,5),(1443,53),(1444,5),(1447,5),(1446,5),(1445,13),(1448,29),(1449,5),(1450,1321),(1453,137),(1454,5),(1451,37),(1452,5),(1455,3),(1456,17),(1457,5),(1458,181),(1459,5),(1460,101),(1461,1213),(1462,5),(1465,13),(1464,37),(1463,5),(1466,5),(1467,5),(1470,3),(1469,61),(1468,5),(1471,5),(1472,5),(1473,17)]
set_option maxRecDepth 40000 in
private def cert1473 : PLift (walkWitness s1409 xs1473 = some s1473) :=
  ⟨by decide +kernel⟩
private theorem p1473 : Prefix 1473 s1473.last (Used s1473) :=
  witnessPrefix (n:=1409) (s:=s1409) xs1473 p1409 cert1473.down

private def s1537 : State := ⟨1539,1531,[1539,1538,1535,1534,1533,1532]⟩
private def xs1537 : List (Nat × Nat) := [(1474,5),(1477,5),(1476,5),(1479,3),(1478,5),(1475,13),(1480,5),(1481,41),(1482,5),(1485,3),(1484,13),(1483,5),(1486,5),(1487,5),(1488,29),(1489,5),(1490,17),(1493,113),(1492,13),(1491,5),(1494,3),(1495,821),(1496,37),(1497,5),(1498,13),(1499,5),(1500,29),(1503,3),(1502,17),(1501,5),(1504,13),(1505,1873),(1506,13),(1507,5),(1510,61),(1509,109),(1508,5),(1511,5),(1512,5),(1513,41),(1514,5),(1515,97),(1518,3),(1519,5),(1520,17),(1517,53),(1516,5),(1523,5),(1524,5),(1521,3),(1522,5),(1525,173),(1526,53),(1527,5),(1528,1229),(1529,5),(1532,5),(1531,5),(1530,61),(1533,3),(1534,5),(1535,241),(1538,97),(1539,5)]
set_option maxRecDepth 40000 in
private def cert1537 : PLift (walkWitness s1473 xs1537 = some s1537) :=
  ⟨by decide +kernel⟩
private theorem p1537 : Prefix 1537 s1537.last (Used s1537) :=
  witnessPrefix (n:=1473) (s:=s1473) xs1537 p1473 cert1537.down

private def s1601 : State := ⟨1601,1595,[1601,1598,1599,1596,1597,1600]⟩
private def xs1601 : List (Nat × Nat) := [(1536,3),(1537,5),(1542,41),(1541,5),(1540,17),(1543,13),(1544,5),(1545,13),(1546,29),(1547,5),(1552,337),(1549,5),(1548,5),(1551,3),(1554,3),(1553,5),(1550,569),(1555,5),(1556,929),(1557,5),(1558,13),(1559,5),(1562,5),(1561,5),(1560,101),(1563,3),(1564,5),(1565,409),(1568,17),(1567,353),(1566,5),(1569,3),(1570,37),(1571,13),(1572,5),(1575,3),(1574,17),(1573,5),(1576,5),(1577,5),(1578,313),(1579,5),(1582,5),(1581,5),(1580,61),(1583,37),(1584,5),(1585,193),(1590,5),(1587,3),(1586,5),(1591,1709),(1588,5),(1589,5),(1592,5),(1593,73),(1594,5),(1595,41),(1600,5),(1597,29),(1596,5),(1599,3),(1598,5),(1601,5)]
set_option maxRecDepth 40000 in
private def cert1601 : PLift (walkWitness s1537 xs1601 = some s1601) :=
  ⟨by decide +kernel⟩
private theorem p1601 : Prefix 1601 s1601.last (Used s1601) :=
  witnessPrefix (n:=1537) (s:=s1537) xs1601 p1537 cert1601.down

private def s1665 : State := ⟨1667,1659,[1667,1664,1663,1662,1661,1660]⟩
private def xs1665 : List (Nat × Nat) := [(1602,5),(1605,3),(1604,17),(1603,5),(1606,5),(1607,5),(1610,53),(1609,13),(1608,5),(1611,3),(1612,5),(1613,37),(1614,5),(1615,13),(1616,29),(1617,5),(1620,3),(1619,73),(1618,5),(1621,5),(1622,5),(1623,13),(1624,5),(1627,5),(1626,5),(1625,17),(1628,41),(1629,5),(1630,89),(1633,337),(1632,29),(1631,5),(1634,13),(1635,157),(1636,13),(1637,5),(1638,461),(1639,5),(1640,617),(1641,13),(1642,5),(1643,17),(1644,5),(1645,29),(1648,17),(1649,5),(1646,149),(1647,5),(1650,3),(1651,953),(1652,5),(1653,61),(1654,5),(1655,53),(1656,17),(1657,5),(1660,13),(1659,17),(1658,5),(1661,5),(1662,5),(1663,137),(1664,5),(1667,5)]
set_option maxRecDepth 40000 in
private def cert1665 : PLift (walkWitness s1601 xs1665 = some s1665) :=
  ⟨by decide +kernel⟩
private theorem p1665 : Prefix 1665 s1665.last (Used s1665) :=
  witnessPrefix (n:=1601) (s:=s1601) xs1665 p1601 cert1665.down

private def s1729 : State := ⟨1729,1723,[1729,1728,1727,1726,1725,1724]⟩
private def xs1729 : List (Nat × Nat) := [(1666,5),(1665,73),(1668,3),(1669,5),(1670,421),(1673,13),(1672,17),(1671,5),(1674,3),(1675,13),(1676,233),(1677,5),(1678,509),(1679,5),(1680,13),(1681,37),(1682,5),(1685,1213),(1684,53),(1683,5),(1686,3),(1687,5),(1688,13),(1689,5),(1690,17),(1691,29),(1692,5),(1693,13),(1694,5),(1695,2089),(1698,3),(1699,5),(1696,13),(1697,5),(1702,41),(1701,5),(1700,13),(1705,5),(1704,773),(1703,5),(1706,5),(1707,5),(1708,53),(1709,5),(1712,5),(1711,5),(1710,17),(1713,3),(1714,5),(1717,5),(1716,5),(1719,3),(1718,5),(1721,5),(1722,5),(1715,7),(1720,5),(1723,13),(1724,5),(1725,709),(1726,1373),(1727,5),(1728,17),(1729,5)]
set_option maxRecDepth 40000 in
private def cert1729 : PLift (walkWitness s1665 xs1729 = some s1729) :=
  ⟨by decide +kernel⟩
private theorem p1729 : Prefix 1729 s1729.last (Used s1729) :=
  witnessPrefix (n:=1665) (s:=s1665) xs1729 p1665 cert1729.down

private def s1793 : State := ⟨1795,1787,[1795,1792,1791,1790,1788,1789]⟩
private def xs1793 : List (Nat × Nat) := [(1732,5),(1731,5),(1730,373),(1733,17),(1734,5),(1735,1361),(1736,149),(1737,5),(1738,53),(1739,5),(1740,13),(1741,17),(1742,5),(1745,29),(1744,13),(1743,5),(1746,3),(1747,5),(1750,17),(1755,5),(1748,2477),(1749,5),(1752,3),(1751,5),(1754,61),(1753,5),(1756,5),(1757,5),(1758,13),(1759,5),(1762,5),(1761,5),(1760,29),(1763,97),(1764,5),(1767,3),(1766,5),(1765,13),(1768,37),(1769,5),(1772,5),(1771,5),(1770,13),(1773,3),(1774,5),(1775,17),(1776,241),(1777,5),(1778,29),(1779,5),(1780,337),(1783,181),(1782,1117),(1781,5),(1784,17),(1787,5),(1786,5),(1789,17),(1788,5),(1785,3),(1790,5),(1791,53),(1792,5),(1795,109)]
set_option maxRecDepth 40000 in
private def cert1793 : PLift (walkWitness s1729 xs1793 = some s1793) :=
  ⟨by decide +kernel⟩
private theorem p1793 : Prefix 1793 s1793.last (Used s1793) :=
  witnessPrefix (n:=1729) (s:=s1729) xs1793 p1729 cert1793.down

private def s1857 : State := ⟨1857,1851,[1857,1860,1855,1852,1854,1853]⟩
private def xs1857 : List (Nat × Nat) := [(1794,401),(1793,5),(1796,5),(1797,5),(1798,37),(1799,5),(1800,41),(1801,113),(1802,5),(1805,37),(1804,13),(1803,5),(1806,3),(1807,5),(1808,89),(1809,5),(1810,13),(1813,661),(1812,17),(1811,5),(1814,13),(1815,401),(1816,113),(1817,5),(1818,13),(1819,5),(1820,157),(1821,709),(1822,5),(1823,13),(1824,5),(1825,61),(1826,17),(1827,5),(1830,3),(1829,17),(1828,5),(1831,5),(1832,5),(1835,17),(1834,37),(1833,5),(1836,3),(1837,5),(1840,13),(1839,241),(1838,5),(1841,5),(1842,5),(1843,17),(1844,5),(1847,5),(1846,5),(1849,157),(1848,5),(1845,3),(1850,5),(1853,13),(1854,5),(1851,3),(1852,5),(1855,13),(1860,5),(1857,3)]
set_option maxRecDepth 40000 in
private def cert1857 : PLift (walkWitness s1793 xs1857 = some s1857) :=
  ⟨by decide +kernel⟩
private theorem p1857 : Prefix 1857 s1857.last (Used s1857) :=
  witnessPrefix (n:=1793) (s:=s1793) xs1857 p1793 cert1857.down

private def s1921 : State := ⟨1921,1915,[1921,1918,1919,1920,1917,1916]⟩
private def xs1921 : List (Nat × Nat) := [(1856,5),(1859,73),(1858,5),(1861,5),(1862,5),(1865,1933),(1864,29),(1863,5),(1866,3),(1867,5),(1868,541),(1869,5),(1870,13),(1871,1609),(1872,5),(1873,853),(1874,5),(1875,13),(1878,3),(1879,5),(1876,13),(1877,5),(1880,353),(1881,17),(1882,5),(1883,13),(1884,5),(1885,73),(1886,61),(1887,5),(1888,13),(1889,5),(1890,193),(1891,41),(1892,5),(1899,5),(1896,3),(1893,3),(1894,5),(1897,5),(1898,17),(1895,37),(1900,5),(1901,13),(1902,5),(1903,37),(1904,5),(1905,1093),(1906,29),(1907,5),(1908,2393),(1909,5),(1912,5),(1911,5),(1910,17),(1915,5),(1914,17),(1913,5),(1916,5),(1917,5),(1920,3),(1919,53),(1918,5),(1921,5)]
set_option maxRecDepth 40000 in
private def cert1921 : PLift (walkWitness s1857 xs1921 = some s1921) :=
  ⟨by decide +kernel⟩
private theorem p1921 : Prefix 1921 s1921.last (Used s1921) :=
  witnessPrefix (n:=1857) (s:=s1857) xs1921 p1857 cert1921.down

private def s1985 : State := ⟨1985,1979,[1985,1986,1981,1982,1983,1980]⟩
private def xs1985 : List (Nat × Nat) := [(1922,5),(1923,29),(1924,5),(1927,5),(1926,5),(1929,3),(1928,5),(1925,53),(1930,5),(1931,89),(1932,5),(1935,3),(1934,13),(1933,5),(1936,5),(1937,5),(1940,73),(1939,13),(1938,5),(1941,3),(1942,5),(1945,113),(1944,17),(1943,5),(1946,5),(1947,5),(1948,13),(1949,5),(1950,53),(1953,3),(1952,13),(1951,5),(1954,17),(1957,5),(1956,5),(1955,881),(1960,5),(1961,13),(1958,5),(1959,5),(1962,3),(1963,353),(1964,5),(1965,101),(1966,13),(1967,5),(1970,13),(1971,193),(1968,3),(1969,5),(1972,5),(1973,41),(1974,5),(1975,101),(1980,5),(1977,3),(1976,5),(1983,5),(1982,17),(1979,5),(1978,5),(1981,5),(1986,1237),(1985,89)]
set_option maxRecDepth 40000 in
private def cert1985 : PLift (walkWitness s1921 xs1985 = some s1985) :=
  ⟨by decide +kernel⟩
private theorem p1985 : Prefix 1985 s1985.last (Used s1985) :=
  witnessPrefix (n:=1921) (s:=s1921) xs1985 p1921 cert1985.down

private def s2049 : State := ⟨2049,2043,[2049,2048,2045,2046,2044,2047]⟩
private def xs2049 : List (Nat × Nat) := [(1984,73),(1987,5),(1988,349),(1989,5),(1990,149),(1993,17),(1992,29),(1991,5),(1994,229),(1997,5),(1996,5),(1995,17),(1998,3),(1999,5),(2000,13),(2001,181),(2002,5),(2003,53),(2004,5),(2005,13),(2010,5),(2007,3),(2006,5),(2009,13),(2008,5),(2011,5),(2012,5),(2013,13),(2014,5),(2017,5),(2016,5),(2019,3),(2018,5),(2021,5),(2022,5),(2015,41),(2020,5),(2023,97),(2024,5),(2027,5),(2026,5),(2025,13),(2028,3),(2029,5),(2030,17),(2031,13),(2032,5),(2035,13),(2034,569),(2033,5),(2036,5),(2037,5),(2040,3),(2041,2357),(2038,5),(2039,5),(2042,5),(2047,109),(2044,5),(2043,5),(2046,3),(2045,41),(2048,13),(2049,5)]
set_option maxRecDepth 40000 in
private def cert2049 : PLift (walkWitness s1985 xs2049 = some s2049) :=
  ⟨by decide +kernel⟩
private theorem p2049 : Prefix 2049 s2049.last (Used s2049) :=
  witnessPrefix (n:=1985) (s:=s1985) xs2049 p1985 cert2049.down

private def s2113 : State := ⟨2115,2107,[2115,2112,2111,2108,2109,2110]⟩
private def xs2113 : List (Nat × Nat) := [(2052,3),(2051,5),(2050,17),(2053,193),(2054,5),(2055,41),(2056,53),(2057,5),(2058,73),(2059,5),(2062,5),(2061,5),(2064,3),(2063,5),(2060,13),(2065,5),(2066,101),(2067,5),(2068,17),(2069,5),(2070,13),(2071,1061),(2072,5),(2077,29),(2074,5),(2073,5),(2076,3),(2075,101),(2078,17),(2079,5),(2080,29),(2081,17),(2082,5),(2083,13),(2084,5),(2085,17),(2088,3),(2087,37),(2086,5),(2089,13),(2090,2953),(2091,13),(2092,5),(2095,17),(2096,13),(2093,5),(2094,5),(2097,3),(2098,17),(2099,5),(2102,5),(2101,5),(2106,29),(2103,3),(2100,3),(2105,5),(2110,5),(2109,1753),(2104,13),(2107,5),(2108,277),(2111,5),(2112,5),(2115,3)]
set_option maxRecDepth 40000 in
private def cert2113 : PLift (walkWitness s2049 xs2113 = some s2113) :=
  ⟨by decide +kernel⟩
private theorem p2113 : Prefix 2113 s2113.last (Used s2113) :=
  witnessPrefix (n:=2049) (s:=s2049) xs2113 p2049 cert2113.down

private def s2177 : State := ⟨2173,2171,[2173,2174,2177,2178,2175,2172]⟩
private def xs2177 : List (Nat × Nat) := [(2114,17),(2113,5),(2116,5),(2117,5),(2118,317),(2119,5),(2120,421),(2123,457),(2122,173),(2121,5),(2124,3),(2125,37),(2126,29),(2127,5),(2128,41),(2129,5),(2130,13),(2131,37),(2132,5),(2139,5),(2136,3),(2133,3),(2134,5),(2135,13),(2138,37),(2137,29),(2140,53),(2141,61),(2142,5),(2143,13),(2144,5),(2147,5),(2146,5),(2145,2113),(2148,3),(2149,5),(2152,5),(2151,5),(2154,3),(2153,5),(2150,61),(2155,5),(2156,13),(2157,5),(2160,3),(2159,1229),(2158,5),(2161,5),(2162,5),(2163,181),(2164,5),(2165,1777),(2166,17),(2167,5),(2168,37),(2169,5),(2170,17),(2171,701),(2172,5),(2175,3),(2178,3),(2177,41),(2174,5),(2173,5)]
set_option maxRecDepth 40000 in
private def cert2177 : PLift (walkWitness s2113 xs2177 = some s2177) :=
  ⟨by decide +kernel⟩
private theorem p2177 : Prefix 2177 s2177.last (Used s2177) :=
  witnessPrefix (n:=2113) (s:=s2113) xs2177 p2113 cert2177.down

private def s2241 : State := ⟨2241,2235,[2241,2242,2239,2238,2237,2236]⟩
private def xs2241 : List (Nat × Nat) := [(2176,5),(2183,5),(2182,17),(2179,5),(2184,1009),(2181,3),(2186,13),(2187,5),(2180,1013),(2185,5),(2188,41),(2189,5),(2190,2473),(2191,61),(2192,5),(2193,257),(2194,5),(2195,13),(2196,29),(2197,5),(2198,89),(2199,5),(2200,13),(2201,349),(2202,5),(2203,173),(2204,5),(2205,37),(2206,1249),(2207,5),(2208,13),(2209,5),(2210,41),(2211,137),(2212,5),(2213,13),(2214,5),(2215,53),(2216,401),(2217,5),(2220,3),(2221,13),(2218,5),(2219,5),(2222,5),(2227,97),(2224,5),(2223,5),(2226,3),(2225,13),(2228,149),(2229,5),(2232,3),(2231,5),(2230,457),(2233,89),(2234,5),(2235,2161),(2236,37),(2237,5),(2238,17),(2239,5),(2242,5),(2241,5)]
set_option maxRecDepth 40000 in
private def cert2241 : PLift (walkWitness s2177 xs2241 = some s2241) :=
  ⟨by decide +kernel⟩
private theorem p2241 : Prefix 2241 s2241.last (Used s2241) :=
  witnessPrefix (n:=2177) (s:=s2177) xs2241 p2177 cert2241.down

private def s2305 : State := ⟨2307,2299,[2307,2304,2303,2302,2301,2300]⟩
private def xs2305 : List (Nat × Nat) := [(2240,1181),(2243,13),(2244,5),(2245,937),(2246,269),(2247,5),(2250,3),(2249,73),(2248,5),(2251,5),(2252,5),(2253,89),(2254,5),(2255,17),(2258,13),(2257,241),(2256,5),(2259,3),(2260,13),(2261,661),(2262,5),(2263,61),(2264,5),(2265,13),(2268,3),(2267,17),(2266,5),(2269,13),(2270,2713),(2271,29),(2272,5),(2273,13),(2274,5),(2275,281),(2276,193),(2277,5),(2278,13),(2279,5),(2280,1549),(2283,3),(2282,29),(2281,5),(2284,13),(2285,17),(2286,13),(2287,5),(2288,149),(2289,5),(2290,1801),(2291,13),(2292,5),(2295,3),(2296,173),(2293,5),(2294,5),(2297,5),(2298,1637),(2299,5),(2300,29),(2301,41),(2302,5),(2303,761),(2304,5),(2307,3)]
set_option maxRecDepth 40000 in
private def cert2305 : PLift (walkWitness s2241 xs2305 = some s2305) :=
  ⟨by decide +kernel⟩
private theorem p2305 : Prefix 2305 s2305.last (Used s2305) :=
  witnessPrefix (n:=2241) (s:=s2241) xs2305 p2241 cert2305.down

private def s2369 : State := ⟨2369,2363,[2369,2368,2367,2366,2365,2364]⟩
private def xs2369 : List (Nat × Nat) := [(2306,5),(2305,17),(2308,13),(2309,5),(2310,37),(2311,137),(2312,5),(2313,61),(2314,5),(2315,757),(2316,37),(2317,5),(2320,157),(2321,53),(2318,5),(2319,5),(2322,3),(2323,17),(2324,5),(2325,13),(2328,3),(2327,269),(2326,5),(2329,281),(2330,13),(2333,17),(2332,41),(2331,5),(2334,3),(2337,3),(2336,5),(2335,17),(2338,3049),(2339,5),(2340,17),(2341,29),(2342,5),(2343,13),(2344,5),(2347,5),(2346,5),(2349,3),(2348,5),(2351,5),(2350,13),(2345,5),(2352,7),(2353,17),(2354,5),(2357,5),(2356,5),(2355,13),(2358,3),(2359,5),(2362,5),(2361,5),(2364,3),(2363,5),(2360,1973),(2365,5),(2366,97),(2367,5),(2368,1549),(2369,5)]
set_option maxRecDepth 40000 in
private def cert2369 : PLift (walkWitness s2305 xs2369 = some s2369) :=
  ⟨by decide +kernel⟩
private theorem p2369 : Prefix 2369 s2369.last (Used s2369) :=
  witnessPrefix (n:=2305) (s:=s2305) xs2369 p2305 cert2369.down

private def s2433 : State := ⟨2433,2427,[2433,2430,2431,2432,2429,2428]⟩
private def xs2433 : List (Nat × Nat) := [(2370,17),(2371,2549),(2372,5),(2373,373),(2374,5),(2375,233),(2376,89),(2377,5),(2378,1201),(2379,5),(2382,3),(2381,5),(2380,113),(2383,29),(2384,5),(2385,61),(2388,3),(2387,97),(2386,5),(2389,193),(2390,13),(2391,17),(2392,5),(2393,853),(2394,5),(2395,13),(2396,73),(2397,5),(2400,3),(2403,3),(2398,41),(2399,5),(2402,5),(2401,5),(2404,733),(2407,5),(2406,5),(2409,3),(2408,5),(2411,5),(2410,593),(2405,5),(2412,17),(2415,3),(2414,41),(2413,5),(2416,5),(2417,5),(2418,2341),(2419,5),(2420,157),(2421,13),(2422,5),(2423,73),(2424,5),(2425,17),(2426,3253),(2427,5),(2428,29),(2429,5),(2432,5),(2431,5),(2430,89),(2433,3)]
set_option maxRecDepth 40000 in
private def cert2433 : PLift (walkWitness s2369 xs2433 = some s2433) :=
  ⟨by decide +kernel⟩
private theorem p2433 : Prefix 2433 s2433.last (Used s2433) :=
  witnessPrefix (n:=2369) (s:=s2369) xs2433 p2369 cert2433.down

private def s2497 : State := ⟨2497,2491,[2497,2496,2495,2494,2493,2492]⟩
private def xs2497 : List (Nat × Nat) := [(2434,5),(2435,61),(2438,13),(2437,17),(2436,5),(2439,3),(2442,3),(2441,5),(2440,937),(2443,73),(2444,5),(2445,29),(2446,61),(2447,5),(2448,137),(2449,5),(2450,53),(2453,13),(2454,5),(2451,3),(2452,5),(2459,5),(2456,109),(2455,41),(2458,53),(2457,37),(2460,3),(2461,541),(2462,5),(2463,97),(2464,5),(2465,41),(2466,229),(2467,5),(2468,13),(2469,5),(2470,101),(2473,1117),(2472,13),(2471,5),(2474,53),(2477,5),(2476,5),(2475,17),(2478,3),(2479,5),(2480,53),(2481,13),(2482,5),(2485,197),(2484,97),(2483,5),(2486,5),(2487,5),(2488,521),(2489,5),(2492,5),(2491,5),(2490,109),(2493,3),(2494,5),(2495,37),(2496,61),(2497,5)]
set_option maxRecDepth 40000 in
private def cert2497 : PLift (walkWitness s2433 xs2497 = some s2497) :=
  ⟨by decide +kernel⟩
private theorem p2497 : Prefix 2497 s2497.last (Used s2497) :=
  witnessPrefix (n:=2433) (s:=s2433) xs2497 p2433 cert2497.down

private def s2561 : State := ⟨2561,2555,[2561,2558,2559,2564,2557,2556]⟩
private def xs2561 : List (Nat × Nat) := [(2498,1277),(2499,5),(2502,3),(2501,5),(2500,37),(2503,13),(2504,5),(2507,5),(2506,5),(2505,17),(2508,3),(2509,5),(2510,17),(2513,1069),(2514,5),(2511,3),(2512,5),(2515,17),(2518,13),(2517,569),(2516,5),(2519,61),(2520,13),(2523,3),(2522,17),(2521,5),(2524,73),(2525,13),(2526,409),(2527,5),(2530,41),(2529,709),(2528,5),(2531,5),(2532,5),(2533,13),(2534,5),(2537,5),(2536,5),(2539,97),(2538,5),(2535,3),(2540,5),(2541,421),(2542,5),(2545,37),(2546,13),(2543,5),(2544,5),(2547,3),(2548,2029),(2549,5),(2550,193),(2551,13),(2552,5),(2555,13),(2556,53),(2553,3),(2554,5),(2557,5),(2564,5),(2559,13),(2558,5),(2561,5)]
set_option maxRecDepth 40000 in
private def cert2561 : PLift (walkWitness s2497 xs2561 = some s2561) :=
  ⟨by decide +kernel⟩
private theorem p2561 : Prefix 2561 s2561.last (Used s2561) :=
  witnessPrefix (n:=2497) (s:=s2497) xs2561 p2497 cert2561.down

private def s2625 : State := ⟨2621,2619,[2621,2622,2625,2624,2623,2620]⟩
private def xs2625 : List (Nat × Nat) := [(2560,17),(2563,173),(2562,241),(2565,3),(2566,557),(2567,5),(2568,61),(2569,5),(2572,5),(2571,5),(2570,101),(2575,5),(2574,37),(2573,5),(2576,5),(2577,5),(2578,17),(2579,5),(2582,5),(2581,5),(2580,101),(2583,3),(2584,5),(2585,13),(2586,53),(2587,5),(2588,41),(2589,5),(2590,13),(2591,17),(2592,5),(2595,3),(2594,17),(2593,5),(2596,5),(2597,5),(2598,13),(2599,5),(2600,109),(2601,1933),(2602,5),(2603,13),(2604,5),(2605,157),(2606,37),(2607,5),(2608,17),(2609,5),(2612,5),(2611,5),(2610,13),(2613,3),(2614,5),(2615,73),(2616,13),(2617,5),(2618,61),(2619,5),(2620,41),(2623,113),(2624,5),(2625,17),(2622,3),(2621,5)]
set_option maxRecDepth 40000 in
private def cert2625 : PLift (walkWitness s2561 xs2625 = some s2625) :=
  ⟨by decide +kernel⟩
private theorem p2625 : Prefix 2625 s2625.last (Used s2625) :=
  witnessPrefix (n:=2561) (s:=s2561) xs2625 p2561 cert2625.down

private def s2689 : State := ⟨2689,2683,[2689,2688,2687,2684,2686,2685]⟩
private def xs2689 : List (Nat × Nat) := [(2626,29),(2627,5),(2628,1301),(2629,5),(2630,149),(2631,29),(2632,5),(2633,109),(2634,5),(2637,3),(2636,5),(2639,17),(2638,5),(2635,37),(2640,5),(2643,3),(2642,37),(2641,5),(2644,29),(2647,5),(2646,5),(2645,17),(2648,13),(2649,5),(2650,13),(2653,41),(2652,197),(2651,5),(2654,3517),(2655,13),(2658,3),(2657,1453),(2656,5),(2659,13),(2660,29),(2661,41),(2662,5),(2663,13),(2664,5),(2667,3),(2666,5),(2665,389),(2668,17),(2669,5),(2670,41),(2673,3),(2672,809),(2671,5),(2674,13),(2675,857),(2676,13),(2677,5),(2678,3413),(2679,5),(2680,17),(2681,13),(2682,5),(2685,3),(2686,37),(2683,5),(2684,5),(2687,5),(2688,73),(2689,5)]
set_option maxRecDepth 40000 in
private def cert2689 : PLift (walkWitness s2625 xs2689 = some s2689) :=
  ⟨by decide +kernel⟩
private theorem p2689 : Prefix 2689 s2689.last (Used s2689) :=
  witnessPrefix (n:=2625) (s:=s2625) xs2689 p2625 cert2689.down

private def s2753 : State := ⟨2753,2747,[2753,2750,2751,2752,2749,2748]⟩
private def xs2753 : List (Nat × Nat) := [(2690,61),(2691,257),(2692,5),(2693,17),(2694,5),(2695,229),(2696,509),(2697,5),(2698,89),(2699,5),(2702,5),(2701,5),(2700,1597),(2703,3),(2704,5),(2705,113),(2706,29),(2707,5),(2712,97),(2709,3),(2708,5),(2711,5),(2710,41),(2713,13),(2714,5),(2715,13),(2718,3),(2717,29),(2716,5),(2719,17),(2720,13),(2723,53),(2722,37),(2721,5),(2724,3),(2725,181),(2726,853),(2727,5),(2728,13),(2729,5),(2730,1481),(2731,17),(2732,5),(2733,13),(2734,5),(2735,29),(2740,5),(2739,61),(2736,3),(2737,5),(2742,29),(2741,5),(2738,5),(2745,953),(2744,53),(2743,5),(2746,5),(2747,5),(2748,17),(2749,5),(2752,5),(2751,5),(2750,61),(2753,17)]
set_option maxRecDepth 40000 in
private def cert2753 : PLift (walkWitness s2689 xs2753 = some s2753) :=
  ⟨by decide +kernel⟩
private theorem p2753 : Prefix 2753 s2753.last (Used s2753) :=
  witnessPrefix (n:=2689) (s:=s2689) xs2753 p2689 cert2753.down

private def s2817 : State := ⟨2817,2811,[2817,2816,2815,2814,2813,2812]⟩
private def xs2817 : List (Nat × Nat) := [(2754,5),(2755,2213),(2756,733),(2757,5),(2760,3),(2759,37),(2758,5),(2761,5),(2762,5),(2765,13),(2764,17),(2763,5),(2766,3),(2767,5),(2768,53),(2769,5),(2772,3),(2771,5),(2770,1321),(2773,2909),(2774,5),(2775,941),(2776,29),(2777,5),(2778,17),(2779,5),(2780,13),(2781,389),(2782,5),(2783,101),(2784,5),(2785,13),(2788,3761),(2787,73),(2786,5),(2789,13),(2790,1997),(2791,37),(2792,5),(2793,13),(2794,5),(2795,17),(2800,5),(2801,61),(2798,5),(2797,13),(2796,5),(2799,3),(2802,3),(2805,3),(2804,29),(2803,5),(2806,5),(2807,5),(2808,641),(2809,5),(2810,3229),(2811,13),(2812,5),(2813,1153),(2814,5),(2815,173),(2816,17),(2817,5)]
set_option maxRecDepth 40000 in
private def cert2817 : PLift (walkWitness s2753 xs2817 = some s2817) :=
  ⟨by decide +kernel⟩
private theorem p2817 : Prefix 2817 s2817.last (Used s2817) :=
  witnessPrefix (n:=2753) (s:=s2753) xs2817 p2753 cert2817.down

private def s2881 : State := ⟨2881,2875,[2881,2878,2879,2880,2877,2876]⟩
private def xs2881 : List (Nat × Nat) := [(2818,109),(2819,5),(2820,1237),(2821,53),(2822,5),(2825,193),(2824,41),(2823,5),(2826,3),(2827,5),(2828,37),(2829,5),(2830,313),(2833,1657),(2832,17),(2831,5),(2834,1949),(2837,5),(2836,5),(2835,1049),(2838,3),(2839,5),(2842,5),(2841,5),(2840,233),(2843,13),(2844,5),(2845,13),(2846,17),(2847,5),(2850,3),(2849,13),(2848,5),(2851,5),(2852,5),(2853,293),(2854,5),(2855,193),(2858,41),(2857,13),(2856,5),(2859,3),(2862,3),(2861,5),(2860,73),(2865,5),(2864,37),(2863,5),(2866,5),(2867,5),(2874,5),(2869,17),(2868,5),(2871,3),(2870,13),(2875,5),(2872,397),(2873,61),(2876,5),(2877,5),(2880,3),(2879,17),(2878,5),(2881,5)]
set_option maxRecDepth 40000 in
private def cert2881 : PLift (walkWitness s2817 xs2881 = some s2881) :=
  ⟨by decide +kernel⟩
private theorem p2881 : Prefix 2881 s2881.last (Used s2881) :=
  witnessPrefix (n:=2817) (s:=s2817) xs2881 p2817 cert2881.down

private def s2945 : State := ⟨2945,2939,[2945,2944,2943,2940,2941,2942]⟩
private def xs2945 : List (Nat × Nat) := [(2882,5),(2885,41),(2888,557),(2883,13),(2884,5),(2887,5),(2886,5),(2889,3),(2890,1193),(2891,157),(2892,5),(2893,3089),(2894,5),(2895,173),(2896,137),(2897,5),(2902,13),(2899,5),(2898,5),(2901,3),(2900,17),(2903,2657),(2904,5),(2905,3709),(2906,181),(2907,5),(2908,37),(2909,5),(2910,13),(2911,997),(2912,5),(2913,2269),(2914,5),(2915,13),(2916,41),(2917,5),(2918,17),(2919,5),(2922,3),(2921,5),(2920,29),(2923,17),(2924,5),(2927,5),(2926,5),(2931,797),(2928,3),(2925,3),(2930,5),(2933,257),(2932,421),(2929,5),(2934,241),(2935,17),(2936,13),(2937,5),(2938,29),(2939,5),(2942,5),(2941,5),(2940,13),(2943,3),(2944,5),(2945,37)]
set_option maxRecDepth 40000 in
private def cert2945 : PLift (walkWitness s2881 xs2945 = some s2945) :=
  ⟨by decide +kernel⟩
private theorem p2945 : Prefix 2945 s2945.last (Used s2945) :=
  witnessPrefix (n:=2881) (s:=s2881) xs2945 p2881 cert2945.down

private def s3009 : State := ⟨3009,3003,[3009,3008,3007,3006,3005,3004]⟩
private def xs3009 : List (Nat × Nat) := [(2946,113),(2947,5),(2948,17),(2949,5),(2950,29),(2951,2617),(2952,5),(2953,1153),(2954,5),(2955,317),(2958,3),(2957,2053),(2956,5),(2959,521),(2960,109),(2961,1901),(2962,5),(2967,13),(2964,3),(2963,5),(2966,5),(2973,5),(2968,41),(2965,193),(2970,5),(2969,97),(2972,5),(2971,5),(2974,17),(2975,13),(2976,37),(2977,5),(2980,1873),(2979,13),(2978,5),(2981,5),(2982,5),(2985,3),(2984,101),(2983,5),(2986,5),(2987,5),(2988,13),(2989,5),(2992,5),(2991,5),(2990,809),(2993,97),(2994,5),(2995,61),(2996,29),(2997,5),(2998,41),(2999,5),(3000,673),(3001,13),(3002,5),(3003,17),(3004,5),(3005,557),(3006,13),(3007,5),(3008,29),(3009,5)]
set_option maxRecDepth 40000 in
private def cert3009 : PLift (walkWitness s2945 xs3009 = some s3009) :=
  ⟨by decide +kernel⟩
private theorem p3009 : Prefix 3009 s3009.last (Used s3009) :=
  witnessPrefix (n:=2945) (s:=s2945) xs3009 p2945 cert3009.down

private def s3073 : State := ⟨3075,3067,[3075,3070,3071,3072,3069,3068]⟩
private def xs3073 : List (Nat × Nat) := [(3010,53),(3013,17),(3012,37),(3011,5),(3014,29),(3017,5),(3016,5),(3015,17),(3018,3),(3019,5),(3020,17),(3021,461),(3022,5),(3023,3677),(3024,5),(3025,29),(3030,5),(3027,3),(3026,5),(3029,1321),(3028,5),(3031,5),(3032,5),(3033,17),(3034,5),(3035,349),(3036,109),(3037,5),(3042,233),(3039,3),(3038,5),(3041,5),(3044,449),(3043,5),(3040,29),(3045,5),(3046,1789),(3047,5),(3048,157),(3049,5),(3050,17),(3055,5),(3052,541),(3051,5),(3054,3),(3053,5),(3056,5),(3057,5),(3058,13),(3059,5),(3060,677),(3061,197),(3062,5),(3063,53),(3064,5),(3065,281),(3066,13),(3067,5),(3068,173),(3069,5),(3072,3),(3071,5),(3070,13),(3075,5)]
set_option maxRecDepth 40000 in
private def cert3073 : PLift (walkWitness s3009 xs3073 = some s3073) :=
  ⟨by decide +kernel⟩
private theorem p3073 : Prefix 3073 s3073.last (Used s3073) :=
  witnessPrefix (n:=3009) (s:=s3009) xs3073 p3009 cert3073.down

private def s3137 : State := ⟨3137,3131,[3137,3136,3135,3134,3133,3132]⟩
private def xs3137 : List (Nat × Nat) := [(3076,101),(3073,5),(3074,5),(3077,5),(3082,3889),(3079,5),(3078,5),(3081,3),(3080,797),(3083,397),(3084,5),(3087,3),(3086,5),(3085,53),(3088,13),(3089,5),(3090,929),(3091,1489),(3092,5),(3093,37),(3094,5),(3095,29),(3096,1361),(3097,5),(3100,37),(3101,17),(3098,5),(3099,5),(3102,3),(3105,3),(3104,13),(3103,5),(3106,5),(3107,5),(3110,17),(3109,13),(3108,5),(3111,3),(3112,5),(3115,17),(3114,953),(3113,5),(3116,5),(3117,5),(3118,13),(3119,5),(3120,2309),(3121,41),(3122,5),(3123,13),(3124,5),(3127,5),(3126,5),(3125,73),(3130,5),(3129,37),(3128,5),(3131,5),(3132,5),(3133,137),(3134,5),(3135,17),(3136,13),(3137,5)]
set_option maxRecDepth 40000 in
private def cert3137 : PLift (walkWitness s3073 xs3137 = some s3137) :=
  ⟨by decide +kernel⟩
private theorem p3137 : Prefix 3137 s3137.last (Used s3137) :=
  witnessPrefix (n:=3073) (s:=s3073) xs3137 p3073 cert3137.down

private def s3201 : State := ⟨3201,3195,[3201,3202,3199,3198,3197,3196]⟩
private def xs3201 : List (Nat × Nat) := [(3140,13),(3139,2293),(3138,5),(3141,3),(3142,5),(3143,89),(3144,5),(3145,109),(3146,293),(3147,5),(3150,3),(3149,1753),(3148,5),(3151,5),(3152,5),(3153,29),(3154,5),(3155,1453),(3156,17),(3157,5),(3160,757),(3161,37),(3158,5),(3159,5),(3162,3),(3163,1613),(3164,5),(3167,5),(3166,5),(3169,313),(3168,5),(3165,3),(3170,5),(3173,73),(3172,17),(3171,5),(3174,3),(3175,13),(3178,17),(3177,61),(3176,5),(3179,13),(3182,5),(3181,5),(3184,317),(3183,5),(3180,3),(3185,5),(3186,17),(3187,5),(3188,13),(3189,5),(3190,17),(3191,653),(3192,5),(3195,3),(3194,1481),(3193,5),(3196,5),(3197,5),(3198,37),(3199,5),(3202,5),(3201,5)]
set_option maxRecDepth 40000 in
private def cert3201 : PLift (walkWitness s3137 xs3201 = some s3201) :=
  ⟨by decide +kernel⟩
private theorem p3201 : Prefix 3201 s3201.last (Used s3201) :=
  witnessPrefix (n:=3137) (s:=s3137) xs3201 p3137 cert3201.down

private def s3265 : State := ⟨3265,3259,[3265,3264,3263,3262,3261,3260]⟩
private def xs3265 : List (Nat × Nat) := [(3200,13),(3205,5),(3204,157),(3203,5),(3206,5),(3207,5),(3208,397),(3209,5),(3212,5),(3211,5),(3210,29),(3213,3),(3214,5),(3217,5),(3216,5),(3215,277),(3218,13),(3219,5),(3220,17),(3221,257),(3222,5),(3223,373),(3224,5),(3225,1297),(3226,73),(3227,5),(3228,29),(3229,5),(3232,5),(3231,5),(3234,3),(3233,5),(3230,13),(3235,5),(3238,257),(3239,5),(3240,13),(3237,3),(3236,5),(3241,2693),(3242,5),(3245,449),(3244,53),(3243,5),(3246,3),(3247,5),(3248,13),(3249,5),(3252,3),(3251,5),(3250,773),(3253,29),(3254,5),(3257,5),(3256,5),(3259,13),(3258,5),(3255,3),(3260,5),(3261,13),(3262,5),(3263,1429),(3264,5),(3265,2273)]
set_option maxRecDepth 40000 in
private def cert3265 : PLift (walkWitness s3201 xs3265 = some s3265) :=
  ⟨by decide +kernel⟩
private theorem p3265 : Prefix 3265 s3265.last (Used s3265) :=
  witnessPrefix (n:=3201) (s:=s3201) xs3265 p3201 cert3265.down

private def s3329 : State := ⟨3329,3323,[3329,3328,3327,3326,3324,3325]⟩
private def xs3329 : List (Nat × Nat) := [(3266,13),(3267,5),(3268,181),(3269,5),(3270,113),(3271,17),(3272,5),(3275,29),(3274,17),(3273,5),(3276,3),(3277,5),(3278,37),(3279,5),(3282,3),(3281,5),(3284,97),(3283,5),(3280,13),(3285,5),(3286,29),(3287,5),(3288,17),(3289,5),(3290,1613),(3293,3833),(3294,5),(3291,3),(3292,5),(3295,41),(3296,797),(3297,5),(3298,29),(3299,5),(3300,13),(3301,293),(3302,5),(3305,1109),(3304,13),(3303,5),(3306,3),(3307,5),(3308,3733),(3309,5),(3312,3),(3311,5),(3314,17),(3313,5),(3310,2957),(3315,5),(3318,3),(3317,13),(3316,5),(3319,17),(3322,5),(3321,5),(3320,89),(3325,5),(3324,857),(3323,5),(3326,5),(3327,5),(3328,53),(3329,5)]
set_option maxRecDepth 40000 in
private def cert3329 : PLift (walkWitness s3265 xs3329 = some s3329) :=
  ⟨by decide +kernel⟩
private theorem p3329 : Prefix 3329 s3329.last (Used s3329) :=
  witnessPrefix (n:=3265) (s:=s3265) xs3329 p3265 cert3329.down

private def s3393 : State := ⟨3395,3387,[3395,3392,3391,3388,3389,3390]⟩
private def xs3393 : List (Nat × Nat) := [(3330,2417),(3331,13),(3332,5),(3333,353),(3334,5),(3337,5),(3336,5),(3335,97),(3340,5),(3339,653),(3338,5),(3341,5),(3342,5),(3343,17),(3344,5),(3345,73),(3346,37),(3347,5),(3350,13),(3349,61),(3348,5),(3351,3),(3352,5),(3355,1229),(3354,89),(3353,5),(3356,5),(3357,5),(3358,41),(3359,5),(3360,17),(3361,61),(3362,5),(3363,109),(3364,5),(3365,13),(3366,1237),(3367,5),(3370,17),(3369,13),(3368,5),(3371,5),(3372,5),(3373,17),(3374,5),(3375,149),(3378,3),(3377,13),(3376,5),(3383,5),(3382,13),(3379,5),(3380,2129),(3381,53),(3384,3),(3385,29),(3386,317),(3387,5),(3390,3),(3389,17),(3388,5),(3391,5),(3392,5),(3395,1741)]
set_option maxRecDepth 40000 in
private def cert3393 : PLift (walkWitness s3329 xs3393 = some s3393) :=
  ⟨by decide +kernel⟩
private theorem p3393 : Prefix 3393 s3393.last (Used s3393) :=
  witnessPrefix (n:=3329) (s:=s3329) xs3393 p3329 cert3393.down

private def s3457 : State := ⟨3457,3451,[3457,3456,3455,3454,3453,3452]⟩
private def xs3457 : List (Nat × Nat) := [(3396,13),(3393,3),(3394,5),(3397,5),(3398,113),(3399,5),(3402,3),(3401,5),(3404,17),(3403,5),(3406,5),(3407,5),(3400,1009),(3405,5),(3408,3),(3409,5),(3410,89),(3411,17),(3412,5),(3413,509),(3414,5),(3417,3),(3416,5),(3419,157),(3418,5),(3415,41),(3420,5),(3423,3),(3424,5),(3427,5),(3422,449),(3421,5),(3426,1229),(3425,37),(3428,13),(3429,5),(3430,13),(3431,29),(3432,5),(3433,97),(3434,5),(3435,13),(3438,3),(3437,701),(3436,5),(3439,13),(3440,41),(3441,17),(3442,5),(3443,13),(3444,5),(3445,17),(3446,2333),(3447,5),(3448,13),(3449,5),(3452,5),(3451,5),(3450,233),(3453,3),(3454,5),(3455,97),(3456,13),(3457,5)]
set_option maxRecDepth 40000 in
private def cert3457 : PLift (walkWitness s3393 xs3457 = some s3457) :=
  ⟨by decide +kernel⟩
private theorem p3457 : Prefix 3457 s3457.last (Used s3457) :=
  witnessPrefix (n:=3393) (s:=s3393) xs3457 p3393 cert3457.down

private def s3521 : State := ⟨3521,3515,[3521,3520,3519,3516,3517,3518]⟩
private def xs3521 : List (Nat × Nat) := [(3458,17),(3459,5),(3460,29),(3461,13),(3462,5),(3463,37),(3464,5),(3465,337),(3468,3),(3469,5),(3466,181),(3467,5),(3470,37),(3473,41),(3472,3109),(3471,5),(3474,3),(3475,17),(3478,13),(3477,257),(3476,5),(3479,89),(3480,101),(3481,41),(3482,5),(3483,61),(3484,5),(3487,5),(3486,5),(3489,3),(3488,5),(3485,409),(3490,5),(3491,73),(3492,5),(3493,277),(3494,5),(3495,13),(3496,17),(3497,5),(3500,41),(3499,13),(3498,5),(3501,3),(3502,5),(3505,229),(3504,109),(3503,5),(3506,5),(3507,5),(3508,13),(3509,5),(3510,53),(3511,113),(3512,5),(3513,13),(3514,5),(3515,193),(3518,17),(3517,29),(3516,5),(3519,3),(3520,593),(3521,13)]
set_option maxRecDepth 40000 in
private def cert3521 : PLift (walkWitness s3457 xs3521 = some s3521) :=
  ⟨by decide +kernel⟩
private theorem p3521 : Prefix 3521 s3521.last (Used s3521) :=
  witnessPrefix (n:=3457) (s:=s3457) xs3521 p3457 cert3521.down

private def s3585 : State := ⟨3587,3579,[3587,3584,3583,3580,3581,3582]⟩
private def xs3585 : List (Nat × Nat) := [(3522,5),(3525,3),(3526,13),(3523,5),(3524,5),(3527,5),(3530,13),(3529,17),(3528,5),(3531,3),(3532,5),(3533,61),(3534,5),(3537,3),(3536,5),(3539,109),(3538,5),(3535,73),(3540,5),(3543,3),(3542,17),(3541,5),(3544,37),(3547,5),(3546,5),(3545,977),(3550,5),(3555,5),(3552,3),(3549,3),(3548,5),(3551,5),(3554,277),(3553,5),(3556,5),(3557,5),(3564,5),(3559,13),(3558,5),(3561,3),(3560,1093),(3563,37),(3562,41),(3565,29),(3568,89),(3567,37),(3566,5),(3569,13),(3572,5),(3571,5),(3570,3613),(3573,3),(3574,5),(3577,5),(3576,5),(3575,29),(3578,293),(3579,5),(3582,3),(3581,5),(3580,17),(3583,2477),(3584,5),(3587,5)]
set_option maxRecDepth 40000 in
private def cert3585 : PLift (walkWitness s3521 xs3585 = some s3585) :=
  ⟨by decide +kernel⟩
private theorem p3585 : Prefix 3585 s3585.last (Used s3585) :=
  witnessPrefix (n:=3521) (s:=s3521) xs3585 p3521 cert3585.down

private def s3649 : State := ⟨3649,3643,[3649,3648,3647,3646,3645,3644]⟩
private def xs3649 : List (Nat × Nat) := [(3586,5),(3585,13),(3588,3),(3589,5),(3592,5),(3591,5),(3590,13),(3593,181),(3594,5),(3597,3),(3596,5),(3595,373),(3600,5),(3603,3),(3598,13),(3599,5),(3602,5),(3601,5),(3606,3209),(3607,5),(3604,5),(3605,29),(3608,13),(3609,5),(3610,409),(3611,17),(3612,5),(3613,41),(3614,5),(3615,17),(3616,53),(3617,5),(3620,17),(3623,13),(3624,5),(3621,3),(3618,3),(3619,5),(3622,5),(3625,17),(3626,449),(3627,5),(3628,17),(3629,5),(3630,13),(3633,3),(3634,5),(3631,13),(3632,5),(3639,5),(3636,3),(3635,1381),(3640,5),(3637,53),(3638,13),(3641,5),(3642,5),(3643,13),(3644,5),(3645,17),(3646,29),(3647,5),(3648,37),(3649,5)]
set_option maxRecDepth 40000 in
private def cert3649 : PLift (walkWitness s3585 xs3649 = some s3649) :=
  ⟨by decide +kernel⟩
private theorem p3649 : Prefix 3649 s3649.last (Used s3649) :=
  witnessPrefix (n:=3585) (s:=s3585) xs3649 p3585 cert3649.down

private def s3713 : State := ⟨3713,3707,[3713,3712,3711,3710,3709,3708]⟩
private def xs3713 : List (Nat × Nat) := [(3652,5),(3651,5),(3650,13),(3653,1453),(3654,5),(3655,61),(3656,13),(3657,5),(3660,3),(3659,4021),(3658,5),(3661,5),(3662,5),(3663,29),(3664,5),(3665,1181),(3666,17),(3667,5),(3672,29),(3669,3),(3668,5),(3671,5),(3674,37),(3673,5),(3670,13),(3675,5),(3676,157),(3677,5),(3678,3001),(3679,5),(3680,173),(3681,137),(3682,5),(3683,17),(3684,5),(3685,37),(3686,41),(3687,5),(3688,1597),(3689,5),(3690,13),(3691,2861),(3692,5),(3695,3257),(3694,13),(3693,5),(3696,3),(3697,5),(3704,5),(3701,257),(3698,5),(3699,5),(3700,17),(3703,97),(3702,13),(3705,3),(3706,1657),(3707,5),(3708,13),(3709,5),(3710,73),(3711,89),(3712,5),(3713,17)]
set_option maxRecDepth 40000 in
private def cert3713 : PLift (walkWitness s3649 xs3713 = some s3713) :=
  ⟨by decide +kernel⟩
private theorem p3713 : Prefix 3713 s3713.last (Used s3713) :=
  witnessPrefix (n:=3649) (s:=s3649) xs3713 p3649 cert3713.down

private def s3777 : State := ⟨3777,3771,[3777,3778,3775,3774,3772,3773]⟩
private def xs3777 : List (Nat × Nat) := [(3714,5),(3717,3),(3716,5),(3715,13),(3718,149),(3719,5),(3722,5),(3721,5),(3720,13),(3723,3),(3724,5),(3727,5),(3726,5),(3729,3),(3728,5),(3725,821),(3730,5),(3731,673),(3732,5),(3733,29),(3734,5),(3735,257),(3736,41),(3737,5),(3740,13),(3739,2293),(3738,5),(3741,3),(3742,5),(3747,13),(3744,3),(3743,5),(3746,5),(3745,97),(3748,37),(3749,5),(3750,29),(3751,17),(3752,5),(3753,37),(3754,5),(3755,13),(3758,641),(3759,5),(3756,3),(3757,5),(3760,41),(3761,1021),(3762,5),(3763,577),(3764,5),(3765,521),(3766,89),(3767,5),(3768,13),(3769,5),(3770,277),(3773,17),(3772,13),(3771,5),(3774,3),(3775,53),(3778,17),(3777,149)]
set_option maxRecDepth 40000 in
private def cert3777 : PLift (walkWitness s3713 xs3777 = some s3777) :=
  ⟨by decide +kernel⟩
private theorem p3777 : Prefix 3777 s3777.last (Used s3777) :=
  witnessPrefix (n:=3713) (s:=s3713) xs3777 p3713 cert3777.down

private def s3841 : State := ⟨3843,3835,[3843,3840,3839,3838,3837,3836]⟩
private def xs3841 : List (Nat × Nat) := [(3776,5),(3779,13),(3782,5),(3781,5),(3780,13),(3783,3),(3784,5),(3785,17),(3786,13),(3787,5),(3788,61),(3789,5),(3790,37),(3791,29),(3792,5),(3793,101),(3794,5),(3797,5),(3796,5),(3795,37),(3798,3),(3799,5),(3800,89),(3803,13),(3802,1117),(3801,5),(3804,3),(3805,53),(3810,5),(3807,3),(3806,5),(3811,13),(3808,5),(3809,5),(3812,5),(3813,941),(3814,5),(3815,17),(3818,13),(3817,41),(3816,5),(3819,3),(3820,13),(3821,97),(3822,5),(3823,1877),(3824,5),(3825,13),(3828,3),(3827,53),(3826,5),(3829,13),(3832,5),(3831,5),(3834,3),(3833,5),(3830,29),(3835,5),(3836,17),(3837,5),(3838,13),(3839,5),(3840,229),(3843,3)]
set_option maxRecDepth 40000 in
private def cert3841 : PLift (walkWitness s3777 xs3841 = some s3841) :=
  ⟨by decide +kernel⟩
private theorem p3841 : Prefix 3841 s3841.last (Used s3841) :=
  witnessPrefix (n:=3777) (s:=s3777) xs3841 p3777 cert3841.down

private def s3905 : State := ⟨3907,3899,[3907,3904,3901,3902,3900,3903]⟩
private def xs3905 : List (Nat × Nat) := [(3842,97),(3841,5),(3844,13),(3847,5),(3846,5),(3845,13),(3848,461),(3849,5),(3850,41),(3851,13),(3852,5),(3853,17),(3854,5),(3855,89),(3856,73),(3857,5),(3858,53),(3859,5),(3860,269),(3861,157),(3862,5),(3863,1753),(3864,5),(3865,373),(3866,17),(3867,5),(3868,1129),(3869,5),(3870,17),(3873,3),(3872,4721),(3871,5),(3876,13),(3877,5),(3874,5),(3879,41),(3878,5),(3875,1097),(3880,5),(3881,53),(3882,5),(3883,17),(3884,5),(3885,13),(3888,3),(3887,1277),(3886,5),(3889,53),(3890,13),(3891,41),(3892,5),(3897,17),(3894,3),(3893,5),(3896,5),(3903,5),(3898,13),(3895,1193),(3900,5),(3899,17),(3902,5),(3901,5),(3904,1069),(3907,5)]
set_option maxRecDepth 40000 in
private def cert3905 : PLift (walkWitness s3841 xs3905 = some s3905) :=
  ⟨by decide +kernel⟩
private theorem p3905 : Prefix 3905 s3905.last (Used s3905) :=
  witnessPrefix (n:=3841) (s:=s3841) xs3905 p3841 cert3905.down

private def s3969 : State := ⟨3969,3963,[3969,3968,3967,3966,3965,3964]⟩
private def xs3969 : List (Nat × Nat) := [(3906,5),(3905,317),(3910,5),(3909,61),(3908,5),(3911,5),(3912,5),(3915,3),(3916,13),(3913,5),(3914,5),(3917,5),(3918,97),(3919,5),(3920,2017),(3921,17),(3922,5),(3925,3313),(3924,2909),(3923,5),(3926,5),(3927,5),(3930,3),(3933,3),(3928,29),(3929,5),(3932,5),(3931,5),(3934,113),(3935,1637),(3936,29),(3937,5),(3938,17),(3939,5),(3940,97),(3941,41),(3942,5),(3943,461),(3944,5),(3945,241),(3946,349),(3947,5),(3948,113),(3949,5),(3950,13),(3951,17),(3952,5),(3953,29),(3954,5),(3955,13),(3956,73),(3957,5),(3958,821),(3959,5),(3960,61),(3961,281),(3962,5),(3963,13),(3964,5),(3965,29),(3966,1153),(3967,5),(3968,13),(3969,5)]
set_option maxRecDepth 40000 in
private def cert3969 : PLift (walkWitness s3905 xs3969 = some s3969) :=
  ⟨by decide +kernel⟩
private theorem p3969 : Prefix 3969 s3969.last (Used s3969) :=
  witnessPrefix (n:=3905) (s:=s3905) xs3969 p3905 cert3969.down

private def s4033 : State := ⟨4031,4027,[4031,4032,4033,4030,4029,4028]⟩
private def xs4033 : List (Nat × Nat) := [(3970,1621),(3971,61),(3972,5),(3973,41),(3974,5),(3975,37),(3976,13),(3977,5),(3978,89),(3979,5),(3980,3881),(3981,13),(3982,5),(3983,1601),(3984,5),(3985,17),(3986,1229),(3987,5),(3990,3),(3989,157),(3988,5),(3991,5),(3992,5),(3993,653),(3994,5),(3995,101),(3998,13),(3997,2441),(3996,5),(3999,3),(4002,3),(4001,5),(4004,1609),(4003,5),(4000,1381),(4005,5),(4006,17),(4007,5),(4008,449),(4009,5),(4012,5),(4011,5),(4010,29),(4013,13),(4014,5),(4015,13),(4020,5),(4017,3),(4016,5),(4019,197),(4018,5),(4021,5),(4022,5),(4023,17),(4024,5),(4025,293),(4026,173),(4027,5),(4028,13),(4029,5),(4030,1013),(4033,17),(4032,13),(4031,5)]
set_option maxRecDepth 40000 in
private def cert4033 : PLift (walkWitness s3969 xs4033 = some s4033) :=
  ⟨by decide +kernel⟩
private theorem p4033 : Prefix 4033 s4033.last (Used s4033) :=
  witnessPrefix (n:=3969) (s:=s3969) xs4033 p3969 cert4033.down

private def s4097 : State := ⟨4097,4091,[4097,4096,4093,4092,4095,4094]⟩
private def xs4097 : List (Nat × Nat) := [(4038,5),(4035,3),(4036,17),(4037,5),(4034,5),(4039,37),(4040,17),(4041,13),(4042,5),(4045,17),(4046,13),(4043,5),(4044,5),(4047,3),(4048,2837),(4049,5),(4050,109),(4051,521),(4052,5),(4053,17),(4054,5),(4055,37),(4058,29),(4059,5),(4056,3),(4057,5),(4060,97),(4061,113),(4062,5),(4063,1669),(4064,5),(4067,5),(4066,5),(4071,13),(4068,3),(4065,3),(4070,5),(4069,17),(4072,5),(4073,2141),(4074,5),(4075,73),(4076,113),(4077,5),(4078,1709),(4079,5),(4080,13),(4081,29),(4082,5),(4083,1193),(4084,5),(4085,13),(4086,37),(4087,5),(4094,5),(4091,29),(4088,5),(4089,5),(4090,641),(4095,5),(4092,3),(4093,13),(4096,5),(4097,5)]
set_option maxRecDepth 40000 in
private def cert4097 : PLift (walkWitness s4033 xs4097 = some s4097) :=
  ⟨by decide +kernel⟩
private theorem p4097 : Prefix 4097 s4097.last (Used s4097) :=
  witnessPrefix (n:=4033) (s:=s4033) xs4097 p4033 cert4097.down

private def s4161 : State := ⟨4165,4155,[4165,4160,4159,4158,4157,4156]⟩
private def xs4161 : List (Nat × Nat) := [(4098,13),(4099,5),(4100,4801),(4101,5113),(4102,5),(4103,4909),(4104,5),(4105,41),(4106,13),(4107,5),(4108,17),(4109,5),(4110,29),(4111,13),(4112,5),(4113,593),(4114,5),(4115,1873),(4118,17),(4119,5),(4116,3),(4117,5),(4120,157),(4121,17),(4122,5),(4123,37),(4124,5),(4125,17),(4126,109),(4127,5),(4128,1733),(4129,5),(4132,5),(4131,5),(4134,3),(4133,5),(4130,61),(4135,5),(4136,1621),(4137,5),(4138,17),(4139,5),(4142,5),(4141,5),(4140,5297),(4143,3),(4144,5),(4145,13),(4146,41),(4147,5),(4148,73),(4149,5),(4150,13),(4151,3637),(4152,5),(4155,3),(4154,17),(4153,5),(4156,5),(4157,5),(4158,13),(4159,5),(4160,37),(4165,5)]
set_option maxRecDepth 40000 in
private def cert4161 : PLift (walkWitness s4097 xs4161 = some s4161) :=
  ⟨by decide +kernel⟩
private theorem p4161 : Prefix 4161 s4161.last (Used s4161) :=
  witnessPrefix (n:=4097) (s:=s4097) xs4161 p4097 cert4161.down

private def s4225 : State := ⟨4225,4219,[4225,4224,4223,4220,4221,4222]⟩
private def xs4225 : List (Nat × Nat) := [(4162,149),(4161,5),(4164,3),(4163,5),(4166,5),(4167,5),(4168,29),(4169,5),(4170,3593),(4171,13),(4172,5),(4173,181),(4174,5),(4175,73),(4176,13),(4177,5),(4178,41),(4179,5),(4180,293),(4185,5),(4182,3),(4181,5),(4186,17),(4183,5),(4184,5),(4187,5),(4188,3461),(4189,5),(4190,593),(4193,13),(4192,17),(4191,5),(4194,3),(4195,3793),(4196,421),(4197,5),(4200,3),(4201,401),(4198,5),(4199,5),(4202,5),(4203,37),(4204,5),(4207,5),(4206,5),(4205,17),(4208,13),(4209,5),(4210,13),(4211,89),(4212,5),(4213,5197),(4214,5),(4215,13),(4218,3),(4217,1097),(4216,5),(4219,13),(4222,5),(4221,5),(4220,73),(4223,53),(4224,5),(4225,149)]
set_option maxRecDepth 40000 in
private def cert4225 : PLift (walkWitness s4161 xs4225 = some s4225) :=
  ⟨by decide +kernel⟩
private theorem p4225 : Prefix 4225 s4225.last (Used s4225) :=
  witnessPrefix (n:=4161) (s:=s4161) xs4225 p4161 cert4225.down

private def s4289 : State := ⟨4289,4283,[4289,4288,4287,4286,4285,4284]⟩
private def xs4289 : List (Nat × Nat) := [(4226,29),(4227,5),(4228,13),(4229,5),(4230,3989),(4231,97),(4232,5),(4233,257),(4234,5),(4235,109),(4236,13),(4237,5),(4238,373),(4239,5),(4240,17),(4241,13),(4242,5),(4243,29),(4244,5),(4245,89),(4248,3),(4247,73),(4246,5),(4249,17),(4250,241),(4251,1637),(4252,5),(4253,821),(4254,5),(4255,29),(4258,13),(4259,5),(4256,4933),(4257,5),(4260,3),(4261,17),(4262,5),(4263,3697),(4264,5),(4265,61),(4266,137),(4267,5),(4268,109),(4269,5),(4270,601),(4271,37),(4272,5),(4275,3),(4274,13),(4273,5),(4276,5),(4277,5),(4278,17),(4279,5),(4280,13),(4283,17),(4282,1669),(4281,5),(4284,3),(4285,4733),(4286,521),(4287,5),(4288,13),(4289,5)]
set_option maxRecDepth 40000 in
private def cert4289 : PLift (walkWitness s4225 xs4289 = some s4289) :=
  ⟨by decide +kernel⟩
private theorem p4289 : Prefix 4289 s4289.last (Used s4289) :=
  witnessPrefix (n:=4225) (s:=s4225) xs4289 p4225 cert4289.down

private def s4353 : State := ⟨4353,4347,[4353,4352,4351,4350,4349,4348]⟩
private def xs4353 : List (Nat × Nat) := [(4292,5),(4291,5),(4290,17),(4293,3),(4294,5),(4295,17),(4296,1061),(4297,5),(4298,101),(4299,5),(4300,89),(4301,13),(4302,5),(4305,3),(4304,53),(4303,5),(4306,5),(4307,5),(4308,17),(4309,5),(4310,41),(4311,569),(4312,5),(4313,29),(4314,5),(4315,937),(4316,577),(4317,5),(4318,293),(4319,5),(4322,5),(4321,5),(4320,73),(4323,3),(4324,5),(4325,17),(4326,61),(4327,5),(4328,97),(4329,5),(4330,29),(4335,5),(4332,3),(4331,5),(4334,17),(4333,5),(4336,5),(4337,5),(4340,37),(4339,13),(4338,5),(4341,3),(4342,5),(4343,929),(4344,5),(4345,13),(4346,17),(4347,5),(4348,4073),(4349,5),(4350,661),(4351,37),(4352,5),(4353,13)]
set_option maxRecDepth 40000 in
private def cert4353 : PLift (walkWitness s4289 xs4353 = some s4353) :=
  ⟨by decide +kernel⟩
private theorem p4353 : Prefix 4353 s4353.last (Used s4353) :=
  witnessPrefix (n:=4289) (s:=s4289) xs4353 p4289 cert4353.down

private def s4417 : State := ⟨4419,4411,[4419,4416,4413,4414,4417,4412]⟩
private def xs4417 : List (Nat × Nat) := [(4354,5),(4355,1489),(4356,461),(4357,5),(4358,13),(4359,5),(4362,3),(4361,5),(4364,13),(4363,5),(4360,677),(4365,5),(4366,13),(4367,5),(4372,37),(4369,5),(4368,5),(4371,3),(4370,13),(4373,17),(4374,5),(4377,3),(4376,5),(4375,17),(4378,1217),(4379,5),(4380,17),(4383,3),(4382,41),(4381,5),(4384,29),(4387,5),(4386,5),(4389,3),(4388,5),(4385,13),(4390,5),(4395,5),(4392,3),(4391,5),(4396,13),(4393,5),(4394,5),(4397,5),(4398,61),(4399,5),(4400,29),(4401,1069),(4402,5),(4403,97),(4404,5),(4405,13),(4406,4177),(4407,5),(4408,1021),(4409,5),(4410,13),(4411,53),(4412,5),(4417,4933),(4414,5),(4413,5),(4416,3),(4419,3)]
set_option maxRecDepth 40000 in
private def cert4417 : PLift (walkWitness s4353 xs4417 = some s4417) :=
  ⟨by decide +kernel⟩
private theorem p4417 : Prefix 4417 s4417.last (Used s4417) :=
  witnessPrefix (n:=4353) (s:=s4353) xs4417 p4353 cert4417.down

private def s4481 : State := ⟨4485,4475,[4485,4480,4479,4478,4477,4476]⟩
private def xs4481 : List (Nat × Nat) := [(4418,5),(4415,281),(4420,5),(4425,5),(4422,3),(4421,5),(4424,17),(4423,5),(4426,5),(4427,5),(4428,409),(4429,5),(4430,5849),(4431,13),(4432,5),(4433,41),(4434,5),(4437,3),(4436,5),(4435,13),(4438,61),(4439,5),(4440,73),(4441,53),(4442,5),(4443,6053),(4444,5),(4445,5281),(4446,29),(4447,5),(4448,17),(4449,5),(4450,1697),(4451,4001),(4452,5),(4453,109),(4454,5),(4457,5),(4456,5),(4455,37),(4458,3),(4459,5),(4462,5),(4461,5),(4460,17),(4463,149),(4464,5),(4465,17),(4466,4513),(4467,5),(4468,1709),(4469,5),(4470,13),(4473,3),(4472,293),(4471,5),(4476,37),(4475,337),(4474,13),(4477,5),(4478,17),(4479,5),(4480,193),(4485,5)]
set_option maxRecDepth 40000 in
private def cert4481 : PLift (walkWitness s4417 xs4481 = some s4481) :=
  ⟨by decide +kernel⟩
private theorem p4481 : Prefix 4481 s4481.last (Used s4481) :=
  witnessPrefix (n:=4417) (s:=s4417) xs4481 p4417 cert4481.down

private def s4545 : State := ⟨4543,4539,[4543,4544,4545,4542,4541,4540]⟩
private def xs4545 : List (Nat × Nat) := [(4482,3),(4481,5),(4484,41),(4483,5),(4486,5),(4487,5),(4488,13),(4489,5),(4490,101),(4491,241),(4492,5),(4493,37),(4494,5),(4495,17),(4496,13),(4497,5),(4500,3),(4499,97),(4498,5),(4501,5),(4502,5),(4503,137),(4504,5),(4507,5),(4506,5),(4505,41),(4508,373),(4509,5),(4510,953),(4513,229),(4512,73),(4511,5),(4518,5),(4515,3),(4514,41),(4517,5),(4516,5),(4523,5),(4520,257),(4519,61),(4522,5),(4521,5),(4524,3),(4527,3),(4526,5),(4529,29),(4528,5),(4525,233),(4530,5),(4531,617),(4532,5),(4533,17),(4534,5),(4535,13),(4536,37),(4537,5),(4538,1733),(4539,5),(4540,13),(4541,277),(4542,5),(4545,3),(4544,29),(4543,5)]
set_option maxRecDepth 40000 in
private def cert4545 : PLift (walkWitness s4481 xs4545 = some s4545) :=
  ⟨by decide +kernel⟩
private theorem p4545 : Prefix 4545 s4545.last (Used s4545) :=
  witnessPrefix (n:=4481) (s:=s4481) xs4545 p4481 cert4545.down

private def s4609 : State := ⟨4609,4603,[4609,4608,4607,4606,4605,4604]⟩
private def xs4609 : List (Nat × Nat) := [(4546,5),(4547,5),(4548,13),(4549,5),(4550,17),(4555,5),(4552,17),(4551,5),(4554,3),(4553,5),(4556,5),(4557,5),(4558,1297),(4559,5),(4562,5),(4561,5),(4560,13),(4563,3),(4564,5),(4565,5573),(4566,13),(4567,5),(4570,13),(4569,53),(4568,5),(4571,5),(4572,5),(4573,37),(4574,5),(4575,733),(4578,3),(4579,5),(4576,1493),(4577,5),(4580,29),(4581,61),(4582,5),(4585,13),(4586,73),(4583,5),(4584,5),(4587,3),(4588,41),(4589,5),(4592,5),(4591,5),(4590,29),(4593,3),(4594,5),(4595,109),(4598,13),(4599,5),(4596,3),(4597,5),(4600,433),(4601,17),(4602,5),(4603,29),(4604,5),(4605,13),(4606,2341),(4607,5),(4608,1453),(4609,5)]
set_option maxRecDepth 40000 in
private def cert4609 : PLift (walkWitness s4545 xs4609 = some s4609) :=
  ⟨by decide +kernel⟩
private theorem p4609 : Prefix 4609 s4609.last (Used s4609) :=
  witnessPrefix (n:=4545) (s:=s4545) xs4609 p4545 cert4609.down

private def s4673 : State := ⟨4673,4667,[4673,4672,4669,4670,4671,4668]⟩
private def xs4673 : List (Nat × Nat) := [(4610,37),(4611,293),(4612,5),(4613,13),(4614,5),(4615,4861),(4616,233),(4617,5),(4618,13),(4619,5),(4620,29),(4623,3),(4622,53),(4621,5),(4624,13),(4625,173),(4626,13),(4627,5),(4630,593),(4631,13),(4628,5),(4629,5),(4632,3),(4635,3),(4634,17),(4633,5),(4636,5),(4637,5),(4638,41),(4639,5),(4640,137),(4641,37),(4642,5),(4645,17),(4644,2729),(4643,5),(4646,5),(4647,5),(4648,17),(4649,5),(4650,4397),(4651,1381),(4652,5),(4653,53),(4654,5),(4657,5),(4656,5),(4655,89),(4660,5),(4661,29),(4658,5),(4659,5),(4662,3),(4663,2473),(4664,5),(4665,13),(4668,3),(4667,241),(4666,5),(4671,53),(4670,109),(4669,13),(4672,5),(4673,193)]
set_option maxRecDepth 40000 in
private def cert4673 : PLift (walkWitness s4609 xs4673 = some s4673) :=
  ⟨by decide +kernel⟩
private theorem p4673 : Prefix 4673 s4673.last (Used s4673) :=
  witnessPrefix (n:=4609) (s:=s4609) xs4673 p4609 cert4673.down

private def s4737 : State := ⟨4737,4731,[4737,4736,4735,4734,4733,4732]⟩
private def xs4737 : List (Nat × Nat) := [(4674,5),(4675,797),(4676,53),(4677,5),(4678,13),(4679,5),(4682,5),(4681,5),(4684,53),(4683,5),(4680,3),(4685,5),(4686,17),(4687,5),(4692,2161),(4689,3),(4688,5),(4691,5),(4690,13),(4695,5),(4696,13),(4693,5),(4694,5),(4697,5),(4700,13),(4703,29),(4702,17),(4699,5),(4698,5),(4701,3),(4704,3),(4705,233),(4706,53),(4707,5),(4708,313),(4709,5),(4712,5),(4711,5),(4710,41),(4713,3),(4714,5),(4715,37),(4716,17),(4717,5),(4718,173),(4719,5),(4720,17),(4721,37),(4722,5),(4725,3),(4724,617),(4723,5),(4726,5),(4727,5),(4728,2381),(4729,5),(4730,13),(4731,641),(4732,5),(4733,17),(4734,5),(4735,13),(4736,29),(4737,5)]
set_option maxRecDepth 40000 in
private def cert4737 : PLift (walkWitness s4673 xs4737 = some s4737) :=
  ⟨by decide +kernel⟩
private theorem p4737 : Prefix 4737 s4737.last (Used s4737) :=
  witnessPrefix (n:=4673) (s:=s4673) xs4737 p4673 cert4737.down

private def s4801 : State := ⟨4801,4795,[4801,4800,4799,4798,4797,4796]⟩
private def xs4801 : List (Nat × Nat) := [(4740,3),(4739,5009),(4738,5),(4741,5),(4742,5),(4743,13),(4744,5),(4745,89),(4746,601),(4747,5),(4748,13),(4749,5),(4750,17),(4751,281),(4752,5),(4753,61),(4754,5),(4757,5),(4756,5),(4755,13),(4758,3),(4759,5),(4762,5),(4761,5),(4760,13),(4765,5),(4764,29),(4763,5),(4766,5),(4767,5),(4770,3),(4771,17),(4768,5),(4769,5),(4772,5),(4775,5821),(4774,157),(4773,5),(4776,3),(4777,5),(4778,4957),(4779,5),(4780,109),(4783,29),(4782,593),(4781,5),(4784,37),(4785,193),(4788,3),(4787,17),(4786,5),(4793,5),(4790,13),(4791,97),(4792,5),(4789,5),(4794,61),(4795,13),(4796,397),(4797,5),(4798,173),(4799,5),(4800,13),(4801,17)]
set_option maxRecDepth 40000 in
private def cert4801 : PLift (walkWitness s4737 xs4801 = some s4801) :=
  ⟨by decide +kernel⟩
private theorem p4801 : Prefix 4801 s4801.last (Used s4801) :=
  witnessPrefix (n:=4737) (s:=s4737) xs4801 p4737 cert4801.down

private def s4865 : State := ⟨4865,4859,[4865,4864,4863,4862,4861,4860]⟩
private def xs4865 : List (Nat × Nat) := [(4802,5),(4803,101),(4804,5),(4805,17),(4806,29),(4807,5),(4808,13),(4809,5),(4812,3),(4811,5),(4810,1009),(4815,5),(4818,3),(4813,41),(4814,5),(4817,5),(4816,5),(4819,13),(4820,197),(4821,13),(4822,5),(4823,29),(4824,5),(4825,61),(4826,13),(4827,5),(4830,3),(4829,6121),(4828,5),(4831,5),(4832,5),(4837,193),(4834,5),(4833,5),(4836,3),(4839,3),(4838,5),(4835,113),(4840,5),(4843,13),(4842,41),(4841,5),(4844,17),(4847,5),(4846,5),(4845,1181),(4848,3),(4849,5),(4852,5),(4851,5),(4854,3),(4853,5),(4850,41),(4855,5),(4856,17),(4857,5),(4860,3),(4859,13),(4858,5),(4861,5),(4862,5),(4863,37),(4864,5),(4865,13)]
set_option maxRecDepth 40000 in
private def cert4865 : PLift (walkWitness s4801 xs4865 = some s4865) :=
  ⟨by decide +kernel⟩
private theorem p4865 : Prefix 4865 s4865.last (Used s4865) :=
  witnessPrefix (n:=4801) (s:=s4801) xs4865 p4801 cert4865.down

private def s4929 : State := ⟨4927,4923,[4927,4926,4929,4928,4925,4924]⟩
private def xs4929 : List (Nat × Nat) := [(4866,193),(4867,5),(4868,89),(4869,5),(4870,6553),(4871,601),(4872,5),(4873,13),(4874,5),(4875,41),(4878,3),(4877,13),(4876,5),(4879,173),(4880,569),(4881,29),(4882,5),(4885,101),(4884,641),(4883,5),(4886,5),(4887,5),(4888,53),(4889,5),(4890,17),(4891,13),(4892,5),(4893,29),(4894,5),(4897,5),(4896,5),(4899,3),(4898,5),(4895,61),(4900,5),(4901,2617),(4902,5),(4903,17),(4904,5),(4905,73),(4906,37),(4907,5),(4910,13),(4909,29),(4908,5),(4911,3),(4912,5),(4913,3181),(4914,5),(4915,1801),(4916,41),(4917,5),(4918,53),(4919,5),(4920,17),(4921,2389),(4922,5),(4923,89),(4924,5),(4925,13),(4928,29),(4929,5),(4926,3),(4927,5)]
set_option maxRecDepth 40000 in
private def cert4929 : PLift (walkWitness s4865 xs4929 = some s4929) :=
  ⟨by decide +kernel⟩
private theorem p4929 : Prefix 4929 s4929.last (Used s4929) :=
  witnessPrefix (n:=4865) (s:=s4865) xs4929 p4865 cert4929.down

private def s4993 : State := ⟨4991,4987,[4991,4992,4993,4990,4989,4988]⟩
private def xs4993 : List (Nat × Nat) := [(4930,829),(4933,73),(4934,5),(4931,13),(4932,5),(4935,3),(4936,61),(4937,5),(4938,13),(4939,5),(4940,509),(4941,17),(4942,5),(4943,13),(4944,5),(4947,3),(4946,5),(4949,13),(4948,5),(4945,193),(4950,5),(4951,13),(4952,5),(4955,617),(4954,733),(4953,5),(4956,3),(4957,5),(4958,17),(4959,5),(4960,157),(4961,337),(4962,5),(4965,3),(4964,113),(4963,5),(4966,5),(4967,5),(4968,29),(4969,5),(4970,149),(4971,17),(4972,5),(4973,241),(4974,5),(4975,17),(4980,5),(4977,3),(4976,5),(4979,89),(4978,5),(4981,5),(4982,5),(4983,2713),(4984,5),(4985,97),(4986,4057),(4987,5),(4988,17),(4989,5),(4990,13),(4993,29),(4992,349),(4991,5)]
set_option maxRecDepth 40000 in
private def cert4993 : PLift (walkWitness s4929 xs4993 = some s4993) :=
  ⟨by decide +kernel⟩
private theorem p4993 : Prefix 4993 s4993.last (Used s4993) :=
  witnessPrefix (n:=4929) (s:=s4929) xs4993 p4929 cert4993.down

private def s5057 : State := ⟨5057,5051,[5057,5056,5055,5054,5053,5052]⟩
private def xs5057 : List (Nat × Nat) := [(4994,233),(4995,13),(4996,313),(4997,5),(4998,41),(4999,5),(5000,389),(5003,337),(5002,13),(5001,5),(5004,3),(5005,17),(5010,5),(5007,3),(5006,5),(5011,193),(5008,5),(5009,5),(5012,5),(5013,3673),(5014,5),(5017,5),(5016,5),(5015,13),(5018,53),(5019,5),(5020,257),(5021,13),(5022,5),(5023,401),(5024,5),(5027,5),(5026,5),(5025,17),(5028,3),(5029,5),(5030,769),(5031,109),(5032,5),(5039,5),(5038,5),(5033,37),(5034,5),(5037,3),(5036,5),(5041,6449),(5042,5),(5035,6397),(5040,5),(5043,3),(5044,5),(5047,5),(5046,5),(5045,89),(5048,17),(5049,5),(5052,3),(5051,5),(5050,73),(5053,13),(5054,5),(5055,13),(5056,17),(5057,5)]
set_option maxRecDepth 40000 in
private def cert5057 : PLift (walkWitness s4993 xs5057 = some s5057) :=
  ⟨by decide +kernel⟩
private theorem p5057 : Prefix 5057 s5057.last (Used s5057) :=
  witnessPrefix (n:=4993) (s:=s4993) xs5057 p4993 cert5057.down

private def s5121 : State := ⟨5117,5115,[5117,5116,5121,5120,5119,5118]⟩
private def xs5121 : List (Nat × Nat) := [(5058,61),(5059,5),(5060,13),(5061,5393),(5062,5),(5065,17),(5064,677),(5063,5),(5066,5),(5067,5),(5068,13),(5069,5),(5072,5),(5071,5),(5070,1361),(5073,3),(5074,5),(5077,5),(5076,5),(5079,3),(5078,5),(5081,5),(5080,13),(5075,5),(5082,7),(5083,5569),(5084,5),(5085,37),(5086,13),(5087,5),(5088,137),(5089,5),(5090,17),(5091,37),(5092,5),(5093,113),(5094,5),(5095,277),(5096,29),(5097,5),(5098,353),(5099,5),(5100,53),(5101,89),(5102,5),(5105,13),(5106,101),(5103,3),(5104,5),(5107,5),(5108,4861),(5109,5),(5112,3),(5111,5),(5110,17),(5113,41),(5114,5),(5115,389),(5118,3),(5119,5),(5120,13),(5121,41),(5116,17),(5117,5)]
set_option maxRecDepth 40000 in
private def cert5121 : PLift (walkWitness s5057 xs5121 = some s5121) :=
  ⟨by decide +kernel⟩
private theorem p5121 : Prefix 5121 s5121.last (Used s5121) :=
  witnessPrefix (n:=5057) (s:=s5057) xs5121 p5057 cert5121.down

private def s5185 : State := ⟨5185,5179,[5185,5180,5183,5184,5181,5182]⟩
private def xs5185 : List (Nat × Nat) := [(5122,29),(5125,5701),(5124,13),(5123,5),(5126,5),(5127,5),(5128,17),(5129,5),(5130,41),(5133,3),(5132,13),(5131,5),(5134,1013),(5135,89),(5138,17),(5137,13),(5136,5),(5139,3),(5140,109),(5141,17),(5142,5),(5145,3),(5144,17),(5143,5),(5146,5),(5147,5),(5148,617),(5149,5),(5150,241),(5151,13),(5152,5),(5153,53),(5154,5),(5155,277),(5156,1321),(5157,5),(5158,17),(5159,5),(5162,5),(5161,5),(5166,5113),(5163,3),(5160,3),(5165,5),(5164,37),(5167,5),(5168,1109),(5169,5),(5170,73),(5171,29),(5172,5),(5173,4217),(5174,5),(5175,17),(5178,3),(5179,5),(5176,3637),(5177,5),(5182,149),(5181,5),(5184,3),(5183,5),(5180,13),(5185,5)]
set_option maxRecDepth 40000 in
private def cert5185 : PLift (walkWitness s5121 xs5185 = some s5185) :=
  ⟨by decide +kernel⟩
private theorem p5185 : Prefix 5185 s5185.last (Used s5185) :=
  witnessPrefix (n:=5121) (s:=s5121) xs5185 p5121 cert5185.down

private def s5249 : State := ⟨5249,5243,[5249,5248,5245,5246,5247,5244]⟩
private def xs5249 : List (Nat × Nat) := [(5188,101),(5187,137),(5186,5),(5189,17),(5190,13),(5191,61),(5192,5),(5193,397),(5194,5),(5195,2137),(5196,17),(5197,5),(5198,13),(5199,5),(5200,29),(5201,97),(5202,5),(5203,13),(5204,5),(5205,269),(5206,53),(5207,5),(5210,4813),(5211,13),(5208,3),(5209,5),(5212,5),(5213,17),(5214,5),(5215,1229),(5216,13),(5217,5),(5218,6581),(5219,5),(5220,6329),(5221,1069),(5222,5),(5225,29),(5224,137),(5223,5),(5226,3),(5227,5),(5228,197),(5229,5),(5230,17),(5233,13),(5232,37),(5231,5),(5234,4133),(5237,5),(5236,5),(5235,53),(5238,3),(5239,5),(5240,181),(5241,29),(5242,5),(5243,17),(5244,5),(5247,3),(5246,5),(5245,157),(5248,13),(5249,5)]
set_option maxRecDepth 40000 in
private def cert5249 : PLift (walkWitness s5185 xs5249 = some s5249) :=
  ⟨by decide +kernel⟩
private theorem p5249 : Prefix 5249 s5249.last (Used s5249) :=
  witnessPrefix (n:=5185) (s:=s5185) xs5249 p5185 cert5249.down

private def s5313 : State := ⟨5313,5307,[5313,5312,5311,5310,5309,5308]⟩
private def xs5313 : List (Nat × Nat) := [(5250,13),(5251,1873),(5252,5),(5253,41),(5254,5),(5255,13),(5256,757),(5257,5),(5258,29),(5259,5),(5260,17),(5261,257),(5262,5),(5263,13),(5264,5),(5267,5),(5266,5),(5265,829),(5268,3),(5269,5),(5270,29),(5275,5),(5272,389),(5271,5),(5274,3),(5273,5),(5276,5),(5277,5),(5278,461),(5279,5),(5280,1009),(5281,13),(5282,5),(5285,13),(5284,41),(5283,5),(5286,3),(5287,5),(5288,317),(5289,5),(5292,3),(5291,5),(5294,257),(5293,5),(5290,109),(5295,5),(5298,3),(5297,17),(5296,5),(5299,7001),(5302,5),(5301,5),(5304,3),(5303,5),(5300,17),(5305,5),(5308,17),(5307,101),(5306,5),(5309,4973),(5310,6689),(5311,17),(5312,5),(5313,37)]
set_option maxRecDepth 40000 in
private def cert5313 : PLift (walkWitness s5249 xs5313 = some s5313) :=
  ⟨by decide +kernel⟩
private theorem p5313 : Prefix 5313 s5313.last (Used s5313) :=
  witnessPrefix (n:=5249) (s:=s5249) xs5313 p5249 cert5313.down

private def s5377 : State := ⟨5377,5371,[5377,5376,5375,5373,5374,5372]⟩
private def xs5377 : List (Nat × Nat) := [(5314,5),(5315,13),(5316,29),(5317,5),(5320,17),(5319,13),(5318,5),(5321,5),(5322,5),(5323,5981),(5324,5),(5325,109),(5326,41),(5327,5),(5328,13),(5329,5),(5332,5),(5331,5),(5334,3),(5333,5),(5336,5),(5335,6317),(5330,5),(5339,181),(5338,5),(5337,877),(5340,3),(5341,13),(5342,5),(5343,73),(5344,5),(5345,17),(5346,13),(5347,5),(5348,2281),(5349,5),(5350,37),(5351,557),(5352,5),(5355,3),(5354,449),(5353,5),(5356,5),(5357,5),(5358,109),(5359,5),(5362,5),(5361,5),(5364,3),(5363,5),(5360,13),(5365,5),(5366,17),(5367,5),(5368,89),(5369,5),(5372,5),(5371,5),(5374,149),(5373,5),(5370,3),(5375,5),(5376,41),(5377,5)]
set_option maxRecDepth 40000 in
private def cert5377 : PLift (walkWitness s5313 xs5377 = some s5377) :=
  ⟨by decide +kernel⟩
private theorem p5377 : Prefix 5377 s5377.last (Used s5377) :=
  witnessPrefix (n:=5313) (s:=s5313) xs5377 p5313 cert5377.down

private def s5441 : State := ⟨5441,5435,[5441,5438,5439,5436,5437,5440]⟩
private def xs5441 : List (Nat × Nat) := [(5378,1549),(5379,5),(5380,13),(5381,37),(5382,5),(5383,17),(5384,5),(5385,13),(5386,29),(5387,5),(5390,101),(5391,241),(5388,3),(5389,5),(5392,5),(5393,13),(5394,5),(5395,53),(5396,17),(5397,5),(5398,13),(5399,5),(5400,17),(5401,7229),(5402,5),(5403,29),(5404,5),(5405,4013),(5406,13),(5407,5),(5408,41),(5409,5),(5410,173),(5411,13),(5412,5),(5413,17),(5414,5),(5415,29),(5416,73),(5417,5),(5418,37),(5419,5),(5420,2557),(5421,181),(5422,5),(5427,17),(5424,3),(5423,5),(5426,5),(5429,229),(5428,5),(5425,13),(5430,5),(5431,157),(5432,5),(5433,2293),(5434,5),(5435,61),(5440,5),(5437,197),(5436,5),(5439,3),(5438,5),(5441,5)]
set_option maxRecDepth 40000 in
private def cert5441 : PLift (walkWitness s5377 xs5441 = some s5441) :=
  ⟨by decide +kernel⟩
private theorem p5441 : Prefix 5441 s5441.last (Used s5441) :=
  witnessPrefix (n:=5377) (s:=s5377) xs5441 p5377 cert5441.down

private def s5505 : State := ⟨5507,5499,[5507,5504,5503,5502,5501,5500]⟩
private def xs5505 : List (Nat × Nat) := [(5442,5),(5443,229),(5444,5),(5445,13),(5448,3),(5447,53),(5446,5),(5449,97),(5450,13),(5451,17),(5452,5),(5455,1657),(5454,37),(5453,5),(5456,5),(5457,5),(5458,13),(5459,5),(5460,4297),(5461,29),(5462,5),(5463,13),(5464,5),(5467,5),(5466,5),(5465,1549),(5468,37),(5469,5),(5470,97),(5471,13),(5472,5),(5473,29),(5474,5),(5477,5),(5476,5),(5475,13),(5478,3),(5479,5),(5480,881),(5481,17),(5482,5),(5485,3701),(5484,17),(5483,5),(5486,5),(5487,5),(5488,421),(5489,5),(5490,29),(5491,89),(5492,5),(5493,353),(5494,5),(5495,2789),(5496,61),(5497,5),(5498,17),(5499,5),(5500,101),(5501,53),(5502,5),(5503,4801),(5504,5),(5507,5)]
set_option maxRecDepth 40000 in
private def cert5505 : PLift (walkWitness s5441 xs5505 = some s5505) :=
  ⟨by decide +kernel⟩
private theorem p5505 : Prefix 5505 s5505.last (Used s5505) :=
  witnessPrefix (n:=5441) (s:=s5441) xs5505 p5441 cert5505.down

private def s5569 : State := ⟨5569,5563,[5569,5568,5567,5566,5565,5564]⟩
private def xs5569 : List (Nat × Nat) := [(5506,5),(5509,41),(5508,5),(5505,3),(5510,5),(5513,89),(5514,5),(5511,3),(5512,5),(5515,29),(5516,1217),(5517,5),(5518,257),(5519,5),(5522,5),(5521,5),(5520,7297),(5523,3),(5524,5),(5527,5),(5526,5),(5525,641),(5530,5),(5529,113),(5528,5),(5531,5),(5532,5),(5535,3),(5534,37),(5533,5),(5536,5),(5537,5),(5538,2273),(5539,5),(5540,41),(5541,13),(5542,5),(5543,109),(5544,5),(5545,113),(5546,61),(5547,5),(5548,29),(5549,5),(5550,229),(5553,3),(5552,17),(5551,5),(5554,929),(5557,5),(5556,5),(5555,269),(5558,13),(5559,5),(5560,29),(5563,17),(5562,1877),(5561,5),(5564,41),(5565,3877),(5566,17),(5567,5),(5568,2617),(5569,5)]
set_option maxRecDepth 40000 in
private def cert5569 : PLift (walkWitness s5505 xs5569 = some s5569) :=
  ⟨by decide +kernel⟩
private theorem p5569 : Prefix 5569 s5569.last (Used s5569) :=
  witnessPrefix (n:=5505) (s:=s5505) xs5569 p5505 cert5569.down

private def s5633 : State := ⟨5631,5627,[5631,5632,5635,5630,5629,5628]⟩
private def xs5633 : List (Nat × Nat) := [(5570,17),(5573,13),(5574,5),(5571,3),(5572,5),(5575,17),(5576,109),(5577,5),(5580,3),(5579,13),(5578,5),(5581,5),(5582,5),(5583,17),(5584,5),(5587,5),(5586,5),(5589,3),(5588,5),(5585,881),(5590,5),(5591,1621),(5592,5),(5593,13),(5594,5),(5597,5),(5596,5),(5599,13),(5598,5),(5595,3),(5600,5),(5601,13),(5602,5),(5603,37),(5604,5),(5605,317),(5606,13),(5607,5),(5608,73),(5609,5),(5610,149),(5611,101),(5612,5),(5613,41),(5614,5),(5617,5),(5616,5),(5615,1753),(5620,5),(5621,17),(5618,5),(5619,5),(5622,3),(5625,3),(5624,6733),(5623,5),(5626,5),(5627,5),(5628,5413),(5629,5),(5630,53),(5635,5),(5632,37),(5631,5)]
set_option maxRecDepth 40000 in
private def cert5633 : PLift (walkWitness s5569 xs5633 = some s5633) :=
  ⟨by decide +kernel⟩
private theorem p5633 : Prefix 5633 s5633.last (Used s5633) :=
  witnessPrefix (n:=5569) (s:=s5569) xs5633 p5569 cert5633.down

private def s5697 : State := ⟨5697,5691,[5697,5696,5695,5694,5693,5692]⟩
private def xs5697 : List (Nat × Nat) := [(5634,3),(5633,5),(5636,5),(5637,5),(5638,17),(5639,5),(5640,13),(5643,3),(5642,113),(5641,5),(5646,157),(5645,37),(5644,13),(5647,5),(5652,173),(5649,3),(5648,5),(5651,5),(5650,17),(5653,29),(5654,5),(5655,17),(5656,1097),(5657,5),(5658,13),(5659,5),(5660,53),(5661,6221),(5662,5),(5663,41),(5664,5),(5667,3),(5666,5),(5665,13),(5668,4493),(5669,5),(5670,4673),(5671,13),(5672,5),(5675,13),(5674,5261),(5673,5),(5676,3),(5677,5),(5682,17),(5679,3),(5678,5),(5681,5),(5680,73),(5683,4093),(5684,5),(5685,17),(5686,97),(5687,5),(5688,733),(5689,5),(5692,5),(5691,5),(5690,349),(5693,101),(5694,5),(5695,41),(5696,241),(5697,5)]
set_option maxRecDepth 40000 in
private def cert5697 : PLift (walkWitness s5633 xs5697 = some s5697) :=
  ⟨by decide +kernel⟩
private theorem p5697 : Prefix 5697 s5697.last (Used s5697) :=
  witnessPrefix (n:=5633) (s:=s5633) xs5697 p5633 cert5697.down

private def s5761 : State := ⟨5759,5755,[5759,5758,5761,5760,5756,5757]⟩
private def xs5761 : List (Nat × Nat) := [(5698,3529),(5699,5),(5700,1877),(5701,6133),(5702,5),(5703,5021),(5704,5),(5705,13),(5706,17),(5707,5),(5708,73),(5709,5),(5710,13),(5715,5),(5712,3),(5711,5),(5714,13),(5713,5),(5716,5),(5717,5),(5718,13),(5719,5),(5720,37),(5723,101),(5722,13),(5721,5),(5724,3),(5725,4201),(5726,5393),(5727,5),(5730,3),(5729,373),(5728,5),(5731,5),(5732,5),(5733,1697),(5734,5),(5735,3449),(5736,13),(5737,5),(5738,3541),(5739,5),(5740,17),(5745,5),(5742,3),(5741,5),(5744,53),(5743,5),(5746,5),(5747,5),(5750,17),(5749,193),(5748,5),(5751,3),(5752,5),(5753,17),(5754,5),(5757,3),(5756,5),(5755,113),(5760,5),(5761,97),(5758,5),(5759,5)]
set_option maxRecDepth 40000 in
private def cert5761 : PLift (walkWitness s5697 xs5761 = some s5761) :=
  ⟨by decide +kernel⟩
private theorem p5761 : Prefix 5761 s5761.last (Used s5761) :=
  witnessPrefix (n:=5697) (s:=s5697) xs5761 p5697 cert5761.down

private def s5825 : State := ⟨5823,5819,[5823,5824,5827,5822,5821,5820]⟩
private def xs5825 : List (Nat × Nat) := [(5762,5),(5763,29),(5764,5),(5765,617),(5766,53),(5767,5),(5768,677),(5769,5),(5770,13),(5771,113),(5772,5),(5773,137),(5774,5),(5775,13),(5778,3),(5777,389),(5776,5),(5779,13),(5780,29),(5781,73),(5782,5),(5783,13),(5784,5),(5787,3),(5786,5),(5785,41),(5788,2137),(5789,5),(5790,61),(5791,17),(5792,5),(5795,229),(5796,13),(5793,3),(5794,5),(5797,5),(5798,409),(5799,5),(5802,3),(5801,5),(5800,13),(5803,2609),(5804,5),(5805,197),(5808,3),(5807,17),(5806,5),(5809,73),(5810,4273),(5813,17),(5812,89),(5811,5),(5814,3),(5817,3),(5816,5),(5815,2693),(5818,13),(5819,5),(5820,1009),(5821,17),(5822,5),(5827,13),(5824,5),(5823,5)]
set_option maxRecDepth 40000 in
private def cert5825 : PLift (walkWitness s5761 xs5825 = some s5825) :=
  ⟨by decide +kernel⟩
private theorem p5825 : Prefix 5825 s5825.last (Used s5825) :=
  witnessPrefix (n:=5761) (s:=s5761) xs5825 p5761 cert5825.down

private def s5889 : State := ⟨5889,5883,[5889,5886,5887,5884,5888,5885]⟩
private def xs5889 : List (Nat × Nat) := [(5826,3),(5829,3),(5828,5),(5825,109),(5830,5),(5831,37),(5832,5),(5833,1889),(5834,5),(5835,13),(5836,173),(5837,5),(5838,17),(5839,5),(5840,13),(5841,6701),(5842,5),(5847,29),(5844,3),(5843,5),(5846,5),(5845,353),(5850,5),(5849,29),(5848,5),(5851,5),(5852,5),(5853,13),(5854,5),(5855,17),(5860,5),(5857,641),(5856,5),(5859,3),(5858,5),(5861,5),(5862,5),(5865,3),(5866,13),(5863,5),(5864,5),(5867,5),(5868,37),(5869,5),(5870,109),(5871,449),(5872,5),(5873,137),(5874,5),(5875,281),(5876,17),(5877,5),(5880,3),(5879,97),(5878,5),(5881,5),(5882,5),(5885,13),(5888,773),(5883,41),(5884,5),(5887,5),(5886,5),(5889,3)]
set_option maxRecDepth 40000 in
private def cert5889 : PLift (walkWitness s5825 xs5889 = some s5889) :=
  ⟨by decide +kernel⟩
private theorem p5889 : Prefix 5889 s5889.last (Used s5889) :=
  witnessPrefix (n:=5825) (s:=s5825) xs5889 p5825 cert5889.down

private def s5953 : State := ⟨5953,5947,[5953,5952,5951,5950,5949,5948]⟩
private def xs5953 : List (Nat × Nat) := [(5892,3),(5891,5),(5894,37),(5893,5),(5896,5),(5895,29),(5890,5),(5897,13),(5900,113),(5899,13),(5898,5),(5901,3),(5902,5),(5903,109),(5904,5),(5905,13),(5906,17),(5907,5),(5908,29),(5909,5),(5910,17),(5913,3),(5912,13),(5911,5),(5914,29),(5917,5),(5916,5),(5919,3),(5918,5),(5921,5),(5922,5),(5915,7),(5920,5),(5925,5),(5924,29),(5923,5),(5926,5),(5927,5),(5928,281),(5929,5),(5932,5),(5931,5),(5930,13),(5933,41),(5934,5),(5935,313),(5936,37),(5937,5),(5938,293),(5939,5),(5940,17),(5941,41),(5942,5),(5943,193),(5944,5),(5947,5),(5946,5),(5945,6977),(5948,13),(5949,5),(5950,41),(5951,7309),(5952,5),(5953,1249)]
set_option maxRecDepth 40000 in
private def cert5953 : PLift (walkWitness s5889 xs5953 = some s5953) :=
  ⟨by decide +kernel⟩
private theorem p5953 : Prefix 5953 s5953.last (Used s5953) :=
  witnessPrefix (n:=5889) (s:=s5889) xs5953 p5889 cert5953.down

private def s6017 : State := ⟨6017,6011,[6017,6016,6015,6014,6013,6012]⟩
private def xs6017 : List (Nat × Nat) := [(5954,5),(5955,97),(5958,3),(5957,509),(5956,5),(5959,1129),(5960,313),(5961,17),(5962,5),(5965,7537),(5964,13),(5963,5),(5966,5),(5967,5),(5970,3),(5969,13),(5968,5),(5971,5),(5972,5),(5973,37),(5974,5),(5977,5),(5976,5),(5979,3),(5978,5),(5975,2969),(5980,5),(5981,1201),(5982,5),(5983,13),(5984,5),(5987,5),(5986,5),(5985,277),(5988,3),(5989,5),(5990,7681),(5991,13),(5992,5),(5993,937),(5994,5),(5995,17),(5996,13),(5997,5),(6000,3),(5999,73),(5998,5),(6001,5),(6002,5),(6005,17),(6004,101),(6003,5),(6006,3),(6007,5),(6008,17),(6009,5),(6010,37),(6011,8081),(6012,5),(6013,149),(6014,5),(6015,101),(6016,37),(6017,5)]
set_option maxRecDepth 40000 in
private def cert6017 : PLift (walkWitness s5953 xs6017 = some s6017) :=
  ⟨by decide +kernel⟩
private theorem p6017 : Prefix 6017 s6017.last (Used s6017) :=
  witnessPrefix (n:=5953) (s:=s5953) xs6017 p5953 cert6017.down

private def s6081 : State := ⟨6081,6075,[6081,6078,6079,6080,6077,6076]⟩
private def xs6081 : List (Nat × Nat) := [(6018,569),(6019,5),(6022,5),(6021,5),(6020,1033),(6023,37),(6024,5),(6025,17),(6026,773),(6027,5),(6030,3),(6029,13),(6028,5),(6031,5),(6032,5),(6033,2293),(6034,5),(6035,13),(6040,5),(6039,349),(6036,3),(6037,5),(6044,5),(6043,5),(6038,1213),(6041,5),(6042,5),(6045,3),(6046,17),(6047,5),(6048,13),(6049,5),(6052,5),(6051,5),(6050,4649),(6053,389),(6054,5),(6057,3),(6056,5),(6055,13),(6058,5413),(6059,5),(6062,5),(6061,5),(6060,13),(6063,3),(6064,5),(6067,5),(6066,5),(6069,3),(6068,5),(6065,17),(6070,5),(6071,577),(6072,5),(6073,41),(6074,5),(6075,709),(6076,17),(6077,5),(6080,13),(6079,17),(6078,5),(6081,3)]
set_option maxRecDepth 40000 in
private def cert6081 : PLift (walkWitness s6017 xs6081 = some s6081) :=
  ⟨by decide +kernel⟩
private theorem p6081 : Prefix 6081 s6081.last (Used s6081) :=
  witnessPrefix (n:=6017) (s:=s6017) xs6081 p6017 cert6081.down

private def s6145 : State := ⟨6145,6139,[6145,6142,6141,6144,6143,6140]⟩
private def xs6145 : List (Nat × Nat) := [(6082,5),(6085,17),(6088,29),(6083,101),(6084,5),(6087,3),(6086,5),(6091,1621),(6090,3413),(6089,37),(6092,5),(6093,17),(6094,5),(6095,13),(6100,5),(6097,7577),(6096,5),(6099,3),(6098,5),(6101,5),(6102,5),(6103,233),(6104,5),(6105,41),(6106,61),(6107,5),(6108,13),(6109,5),(6110,17),(6111,29),(6112,5),(6113,13),(6114,5),(6115,1409),(6116,101),(6117,5),(6118,5281),(6119,5),(6122,5),(6121,5),(6120,13),(6123,3),(6124,5),(6125,317),(6126,13),(6127,5),(6128,29),(6129,5),(6130,229),(6131,17),(6132,5),(6135,3),(6134,521),(6133,5),(6136,5),(6137,5),(6138,853),(6139,5),(6140,29),(6143,13),(6144,5),(6141,3),(6142,5),(6145,13)]
set_option maxRecDepth 40000 in
private def cert6145 : PLift (walkWitness s6081 xs6145 = some s6145) :=
  ⟨by decide +kernel⟩
private theorem p6145 : Prefix 6145 s6145.last (Used s6145) :=
  witnessPrefix (n:=6081) (s:=s6081) xs6145 p6081 cert6145.down

private def s6209 : State := ⟨6209,6203,[6209,6208,6205,6206,6207,6204]⟩
private def xs6209 : List (Nat × Nat) := [(6146,41),(6147,5),(6148,17),(6149,5),(6152,5),(6151,5),(6154,617),(6153,5),(6150,3),(6155,5),(6156,61),(6157,5),(6158,37),(6159,5),(6160,13),(6161,17),(6162,5),(6165,3),(6164,13),(6163,5),(6166,5),(6167,5),(6170,17),(6169,4289),(6168,5),(6171,3),(6172,5),(6173,13),(6174,5),(6175,1609),(6176,349),(6177,5),(6178,13),(6179,5),(6180,6833),(6183,3),(6184,5),(6181,13),(6182,5),(6187,2593),(6186,5),(6185,13),(6188,757),(6189,5),(6190,53),(6191,13),(6192,5),(6195,3),(6194,17),(6193,5),(6196,5),(6197,5),(6198,29),(6199,5),(6200,461),(6201,37),(6202,5),(6203,89),(6204,5),(6207,3),(6206,5),(6205,149),(6208,13),(6209,5)]
set_option maxRecDepth 40000 in
private def cert6209 : PLift (walkWitness s6145 xs6209 = some s6209) :=
  ⟨by decide +kernel⟩
private theorem p6209 : Prefix 6209 s6209.last (Used s6209) :=
  witnessPrefix (n:=6145) (s:=s6145) xs6209 p6145 cert6209.down

private def s6273 : State := ⟨6273,6267,[6273,6270,6271,6272,6269,6268]⟩
private def xs6273 : List (Nat × Nat) := [(6212,5),(6211,5),(6216,13),(6213,3),(6210,3),(6215,5),(6214,29),(6217,5),(6220,41),(6219,4349),(6218,5),(6221,5),(6222,5),(6223,113),(6224,5),(6225,13),(6226,401),(6227,5),(6228,41),(6229,5),(6230,13),(6231,293),(6232,5),(6233,17),(6234,5),(6237,3),(6236,5),(6239,73),(6238,5),(6235,17),(6240,5),(6241,7717),(6242,5),(6243,13),(6244,5),(6247,5),(6246,5),(6245,17),(6248,137),(6249,5),(6250,17),(6251,13),(6252,5),(6253,449),(6254,5),(6257,5),(6256,5),(6255,13),(6258,3),(6259,5),(6262,5),(6261,5),(6260,8501),(6263,173),(6264,5),(6265,73),(6266,53),(6267,5),(6268,97),(6269,5),(6272,5),(6271,5),(6270,1733),(6273,3)]
set_option maxRecDepth 40000 in
private def cert6273 : PLift (walkWitness s6209 xs6273 = some s6273) :=
  ⟨by decide +kernel⟩
private theorem p6273 : Prefix 6273 s6273.last (Used s6273) :=
  witnessPrefix (n:=6209) (s:=s6209) xs6273 p6209 cert6273.down

private def s6337 : State := ⟨6337,6331,[6337,6336,6335,6334,6333,6332]⟩
private def xs6337 : List (Nat × Nat) := [(6274,5),(6275,37),(6280,5),(6277,5701),(6276,5),(6279,3),(6278,5),(6281,5),(6282,5),(6285,3),(6284,29),(6283,5),(6286,5),(6287,5),(6290,53),(6289,13),(6288,5),(6291,3),(6292,5),(6295,1489),(6294,13),(6293,5),(6296,5),(6297,5),(6300,3),(6299,5581),(6298,5),(6301,5),(6302,5),(6303,13),(6304,5),(6305,257),(6306,37),(6307,5),(6308,13),(6309,5),(6310,41),(6311,149),(6312,5),(6313,1213),(6314,5),(6315,1061),(6316,13),(6317,5),(6318,17),(6319,5),(6320,449),(6321,13),(6322,5),(6325,13),(6326,181),(6323,5),(6324,5),(6327,3),(6330,3),(6329,421),(6328,5),(6331,5),(6332,5),(6333,661),(6334,5),(6335,17),(6336,113),(6337,5)]
set_option maxRecDepth 40000 in
private def cert6337 : PLift (walkWitness s6273 xs6337 = some s6337) :=
  ⟨by decide +kernel⟩
private theorem p6337 : Prefix 6337 s6337.last (Used s6337) :=
  witnessPrefix (n:=6273) (s:=s6273) xs6337 p6273 cert6337.down

private def s6401 : State := ⟨6401,6395,[6401,6400,6399,6398,6396,6397]⟩
private def xs6401 : List (Nat × Nat) := [(6338,73),(6339,5),(6340,1913),(6341,829),(6342,5),(6343,29),(6344,5),(6345,157),(6348,3),(6347,17),(6346,5),(6349,29),(6350,61),(6351,41),(6352,5),(6359,5),(6354,13),(6353,5),(6356,5),(6355,5641),(6358,4673),(6361,5),(6360,881),(6357,3),(6362,17),(6363,269),(6364,5),(6365,17),(6370,5),(6367,41),(6366,5),(6369,3),(6368,5),(6371,5),(6372,5),(6373,13),(6374,5),(6375,3089),(6376,1033),(6377,5),(6380,53),(6379,37),(6378,5),(6381,3),(6382,5),(6385,29),(6386,13),(6383,5),(6384,5),(6387,3),(6390,3),(6393,3),(6388,17),(6389,5),(6392,5),(6391,5),(6394,677),(6397,5),(6396,5),(6395,197),(6398,389),(6399,5),(6400,61),(6401,29)]
set_option maxRecDepth 40000 in
private def cert6401 : PLift (walkWitness s6337 xs6401 = some s6401) :=
  ⟨by decide +kernel⟩
private theorem p6401 : Prefix 6401 s6401.last (Used s6401) :=
  witnessPrefix (n:=6337) (s:=s6337) xs6401 p6337 cert6401.down

private def s6465 : State := ⟨6463,6459,[6463,6464,6465,6462,6461,6460]⟩
private def xs6465 : List (Nat × Nat) := [(6402,5),(6403,17),(6404,5),(6407,5),(6406,5),(6405,433),(6408,3),(6409,5),(6410,193),(6411,61),(6412,5),(6417,41),(6414,3),(6413,5),(6416,5),(6415,17),(6418,13),(6419,5),(6420,13),(6421,137),(6422,5),(6423,37),(6424,5),(6425,13),(6428,6301),(6429,5),(6426,3),(6427,5),(6430,17),(6433,53),(6432,13),(6431,5),(6436,4133),(6435,89),(6438,3),(6437,13),(6434,5),(6441,17),(6442,5),(6439,5),(6440,97),(6443,29),(6444,5),(6445,677),(6446,13),(6447,5),(6448,109),(6449,5),(6450,17),(6451,13),(6452,5),(6453,457),(6454,5),(6455,53),(6456,653),(6457,5),(6458,137),(6459,5),(6460,37),(6461,61),(6462,5),(6465,3),(6464,557),(6463,5)]
set_option maxRecDepth 40000 in
private def cert6465 : PLift (walkWitness s6401 xs6465 = some s6465) :=
  ⟨by decide +kernel⟩
private theorem p6465 : Prefix 6465 s6465.last (Used s6465) :=
  witnessPrefix (n:=6401) (s:=s6401) xs6465 p6401 cert6465.down

private def s6529 : State := ⟨6529,6523,[6529,6528,6527,6526,6525,6524]⟩
private def xs6529 : List (Nat × Nat) := [(6466,5),(6467,5),(6468,7649),(6469,5),(6470,89),(6471,17),(6472,5),(6473,409),(6474,5),(6477,3),(6476,5),(6475,29),(6480,5),(6479,233),(6478,5),(6481,5),(6482,5),(6483,41),(6484,5),(6485,13),(6486,2753),(6487,5),(6488,17),(6489,5),(6490,13),(6491,37),(6492,5),(6495,3),(6498,3),(6493,17),(6494,5),(6497,5),(6496,5),(6499,9137),(6502,5),(6501,5),(6500,17),(6503,5261),(6504,5),(6505,17),(6506,769),(6507,5),(6508,53),(6509,5),(6510,101),(6511,13),(6512,5),(6513,1373),(6514,5),(6515,41),(6516,13),(6517,5),(6518,17),(6519,5),(6520,101),(6523,29),(6524,5),(6521,6917),(6522,5),(6525,3),(6526,181),(6527,5),(6528,37),(6529,5)]
set_option maxRecDepth 40000 in
private def cert6529 : PLift (walkWitness s6465 xs6529 = some s6529) :=
  ⟨by decide +kernel⟩
private theorem p6529 : Prefix 6529 s6529.last (Used s6529) :=
  witnessPrefix (n:=6465) (s:=s6465) xs6529 p6465 cert6529.down

private def s6593 : State := ⟨6591,6587,[6591,6592,6593,6590,6589,6588]⟩
private def xs6593 : List (Nat × Nat) := [(6530,157),(6531,53),(6532,5),(6533,61),(6534,5),(6535,17),(6540,5),(6537,3),(6536,5),(6539,53),(6538,5),(6541,5),(6542,5),(6545,61),(6544,1901),(6543,5),(6546,3),(6547,5),(6554,5),(6549,13),(6548,5),(6551,5),(6552,5),(6553,2749),(6550,1153),(6555,5),(6556,17),(6557,5),(6558,137),(6559,5),(6562,5),(6561,5),(6560,53),(6563,457),(6564,5),(6565,37),(6566,6133),(6567,5),(6568,13),(6569,5),(6572,5),(6571,5),(6570,37),(6573,3),(6574,5),(6575,29),(6576,13),(6577,5),(6580,197),(6579,373),(6578,5),(6581,5),(6582,5),(6583,61),(6584,5),(6585,433),(6586,17),(6587,5),(6588,229),(6589,5),(6590,17),(6593,709),(6592,197),(6591,5)]
set_option maxRecDepth 40000 in
private def cert6593 : PLift (walkWitness s6529 xs6593 = some s6593) :=
  ⟨by decide +kernel⟩
private theorem p6593 : Prefix 6593 s6593.last (Used s6593) :=
  witnessPrefix (n:=6529) (s:=s6529) xs6593 p6529 cert6593.down

private def s6657 : State := ⟨6657,6651,[6657,6656,6653,6654,6652,6655]⟩
private def xs6657 : List (Nat × Nat) := [(6594,3),(6595,137),(6596,241),(6597,5),(6600,3),(6603,3),(6602,17),(6599,5),(6598,5),(6601,5),(6604,73),(6605,653),(6606,41),(6607,5),(6608,37),(6609,5),(6610,3593),(6611,101),(6612,5),(6615,3),(6614,13),(6613,5),(6616,5),(6617,5),(6620,2377),(6619,13),(6618,5),(6621,3),(6622,5),(6625,233),(6630,5),(6623,61),(6624,5),(6627,3),(6626,5),(6629,17),(6628,5),(6631,5),(6632,5),(6633,13),(6634,5),(6635,4013),(6636,941),(6637,5),(6638,41),(6639,5),(6640,5981),(6641,13),(6642,5),(6643,3557),(6644,5),(6645,37),(6646,13),(6647,5),(6648,89),(6649,5),(6650,29),(6655,5),(6652,4001),(6651,5),(6654,3),(6653,5),(6656,5),(6657,5)]
set_option maxRecDepth 40000 in
private def cert6657 : PLift (walkWitness s6593 xs6657 = some s6657) :=
  ⟨by decide +kernel⟩
private theorem p6657 : Prefix 6657 s6657.last (Used s6657) :=
  witnessPrefix (n:=6593) (s:=s6593) xs6657 p6593 cert6657.down

private def s6721 : State := ⟨6721,6715,[6721,6720,6719,6718,6717,6716]⟩
private def xs6721 : List (Nat × Nat) := [(6658,17),(6659,5),(6660,113),(6661,461),(6662,5),(6665,13),(6664,8389),(6663,5),(6666,3),(6667,5),(6670,89),(6671,17),(6668,5),(6669,5),(6672,3),(6675,3),(6674,17),(6673,5),(6676,5),(6677,5),(6680,17),(6679,13),(6678,5),(6681,3),(6682,5),(6683,2897),(6684,5),(6685,13),(6688,337),(6687,17),(6686,5),(6689,13),(6690,53),(6691,29),(6692,5),(6693,13),(6694,5),(6695,137),(6696,8677),(6697,5),(6698,13),(6699,5),(6700,3677),(6701,173),(6702,5),(6703,73),(6704,5),(6705,17),(6706,13),(6707,5),(6708,29),(6709,5),(6710,7193),(6711,13),(6712,5),(6713,37),(6714,5),(6715,193),(6716,61),(6717,5),(6718,281),(6719,5),(6720,29),(6721,1777)]
set_option maxRecDepth 40000 in
private def cert6721 : PLift (walkWitness s6657 xs6721 = some s6721) :=
  ⟨by decide +kernel⟩
private theorem p6721 : Prefix 6721 s6721.last (Used s6721) :=
  witnessPrefix (n:=6657) (s:=s6657) xs6721 p6657 cert6721.down

private def s6785 : State := ⟨6783,6779,[6783,6784,6787,6782,6781,6780]⟩
private def xs6785 : List (Nat × Nat) := [(6722,5),(6725,241),(6726,17),(6723,3),(6724,5),(6727,5),(6730,13),(6729,73),(6728,5),(6731,5),(6732,5),(6733,1217),(6734,5),(6737,5),(6736,5),(6739,41),(6738,5),(6735,3),(6740,5),(6741,1429),(6742,5),(6743,17),(6744,5),(6745,13),(6748,17),(6749,5),(6746,881),(6747,5),(6750,3),(6751,421),(6752,5),(6753,97),(6754,5),(6755,2357),(6756,17),(6757,5),(6758,13),(6759,5),(6760,17),(6761,41),(6762,5),(6763,13),(6764,5),(6765,5209),(6766,29),(6767,5),(6768,509),(6769,5),(6770,41),(6771,13),(6772,5),(6773,17),(6774,5),(6775,109),(6776,13),(6777,5),(6778,29),(6779,5),(6780,4409),(6781,397),(6782,5),(6787,17),(6784,5),(6783,5)]
set_option maxRecDepth 40000 in
private def cert6785 : PLift (walkWitness s6721 xs6785 = some s6785) :=
  ⟨by decide +kernel⟩
private theorem p6785 : Prefix 6785 s6785.last (Used s6785) :=
  witnessPrefix (n:=6721) (s:=s6721) xs6785 p6721 cert6785.down

private def s6849 : State := ⟨6849,6843,[6849,6848,6847,6846,6845,6844]⟩
private def xs6849 : List (Nat × Nat) := [(6786,3),(6785,6917),(6788,257),(6789,5),(6790,17),(6793,13),(6792,37),(6791,5),(6794,41),(6795,29),(6796,53),(6797,5),(6800,37),(6801,457),(6798,3),(6799,5),(6802,5),(6803,73),(6804,5),(6807,3),(6806,5),(6805,929),(6808,13),(6809,5),(6810,13),(6811,17),(6812,5),(6813,101),(6814,5),(6815,13),(6816,157),(6817,5),(6820,29),(6819,7457),(6818,5),(6821,5),(6822,5),(6823,13),(6824,5),(6827,5),(6826,5),(6825,53),(6828,3),(6829,5),(6830,37),(6833,17),(6834,5),(6831,3),(6832,5),(6835,41),(6836,13),(6837,5),(6838,61),(6839,5),(6840,1093),(6841,13),(6842,5),(6843,41),(6844,5),(6845,17),(6846,6481),(6847,5),(6848,2777),(6849,5)]
set_option maxRecDepth 40000 in
private def cert6849 : PLift (walkWitness s6785 xs6849 = some s6849) :=
  ⟨by decide +kernel⟩
private theorem p6849 : Prefix 6849 s6849.last (Used s6849) :=
  witnessPrefix (n:=6785) (s:=s6785) xs6849 p6785 cert6849.down

private def s6913 : State := ⟨6913,6907,[6913,6912,6911,6910,6909,6908]⟩
private def xs6913 : List (Nat × Nat) := [(6850,97),(6851,109),(6852,5),(6853,29),(6854,5),(6855,881),(6856,4621),(6857,5),(6858,17),(6859,5),(6860,4481),(6861,37),(6862,5),(6863,353),(6864,5),(6865,29),(6870,5),(6867,3),(6866,5),(6869,7621),(6868,5),(6871,5),(6872,5),(6873,317),(6874,5),(6875,13),(6876,73),(6877,5),(6878,3229),(6879,5),(6880,13),(6881,89),(6882,5),(6885,3),(6884,2837),(6883,5),(6886,5),(6887,5),(6888,13),(6889,5),(6892,5),(6891,5),(6890,521),(6893,37),(6894,5),(6897,3),(6896,5),(6895,17),(6898,4721),(6899,5),(6902,5),(6901,5),(6900,13),(6903,3),(6904,5),(6905,353),(6906,13),(6907,5),(6908,193),(6909,5),(6910,457),(6911,29),(6912,5),(6913,17)]
set_option maxRecDepth 40000 in
private def cert6913 : PLift (walkWitness s6849 xs6913 = some s6913) :=
  ⟨by decide +kernel⟩
private theorem p6913 : Prefix 6913 s6913.last (Used s6913) :=
  witnessPrefix (n:=6849) (s:=s6849) xs6913 p6849 cert6913.down

private def s6977 : State := ⟨6977,6971,[6977,6976,6975,6974,6973,6972]⟩
private def xs6977 : List (Nat × Nat) := [(6914,5),(6915,89),(6916,4969),(6917,5),(6920,2281),(6923,13),(6918,17),(6919,5),(6922,5),(6921,5),(6924,3),(6925,41),(6926,17),(6927,5),(6930,3),(6929,17),(6928,5),(6931,5),(6932,5),(6935,17),(6934,37),(6933,5),(6936,3),(6937,5),(6940,17),(6939,13),(6938,5),(6941,5),(6942,5),(6943,17),(6944,5),(6945,13),(6946,233),(6947,5),(6950,89),(6951,149),(6948,3),(6949,5),(6952,5),(6953,13),(6954,5),(6955,53),(6958,29),(6957,13),(6956,5),(6959,4021),(6960,17),(6963,3),(6964,5),(6961,13),(6962,5),(6965,29),(6966,13),(6967,5),(6968,2677),(6969,5),(6970,89),(6971,13),(6972,5),(6973,157),(6974,5),(6975,41),(6976,509),(6977,5)]
set_option maxRecDepth 40000 in
private def cert6977 : PLift (walkWitness s6913 xs6977 = some s6977) :=
  ⟨by decide +kernel⟩
private theorem p6977 : Prefix 6977 s6977.last (Used s6977) :=
  witnessPrefix (n:=6913) (s:=s6913) xs6977 p6913 cert6977.down

private def s7041 : State := ⟨7041,7035,[7041,7042,7039,7038,7037,7036]⟩
private def xs7041 : List (Nat × Nat) := [(6978,37),(6979,5),(6982,5),(6981,5),(6980,17),(6985,5),(6984,53),(6983,5),(6986,5),(6987,5),(6990,3),(6991,853),(6988,5),(6989,5),(6992,5),(6993,109),(6994,5),(6995,73),(6996,7129),(6997,5),(6998,17),(6999,5),(7002,3),(7001,5),(7000,157),(7003,13),(7004,5),(7005,13),(7006,137),(7007,5),(7008,53),(7009,5),(7010,13),(7011,17),(7012,5),(7013,7537),(7014,5),(7015,17),(7016,41),(7017,5),(7018,13),(7019,5),(7020,1657),(7021,61),(7022,5),(7023,13),(7024,5),(7025,101),(7030,5),(7027,113),(7026,5),(7029,3),(7028,5),(7031,5),(7032,5),(7035,3),(7034,233),(7033,5),(7036,5),(7037,5),(7038,53),(7039,5),(7042,5),(7041,5)]
set_option maxRecDepth 40000 in
private def cert7041 : PLift (walkWitness s6977 xs7041 = some s7041) :=
  ⟨by decide +kernel⟩
private theorem p7041 : Prefix 7041 s7041.last (Used s7041) :=
  witnessPrefix (n:=6977) (s:=s6977) xs7041 p6977 cert7041.down

private def s7105 : State := ⟨7103,7099,[7103,7106,7105,7102,7101,7100]⟩
private def xs7105 : List (Nat × Nat) := [(7040,3733),(7045,5),(7044,17),(7043,5),(7046,5),(7047,5),(7048,41),(7049,5),(7050,181),(7053,3),(7054,5),(7051,17),(7052,5),(7055,13),(7056,29),(7057,5),(7062,13),(7059,3),(7058,5),(7061,5),(7060,53),(7065,5),(7064,1933),(7063,5),(7066,5),(7067,5),(7068,29),(7069,5),(7070,13),(7071,61),(7072,5),(7075,461),(7074,13),(7073,5),(7076,5),(7077,5),(7078,241),(7079,5),(7082,5),(7081,5),(7086,1201),(7083,3),(7080,3),(7085,5),(7084,29),(7087,5),(7088,13),(7089,5),(7092,3),(7091,5),(7090,53),(7093,17),(7094,5),(7095,73),(7096,13),(7097,5),(7098,41),(7099,5),(7100,17),(7101,13),(7102,5),(7105,13),(7106,137),(7103,5)]
set_option maxRecDepth 40000 in
private def cert7105 : PLift (walkWitness s7041 xs7105 = some s7105) :=
  ⟨by decide +kernel⟩
private theorem p7105 : Prefix 7105 s7105.last (Used s7105) :=
  witnessPrefix (n:=7041) (s:=s7041) xs7105 p7041 cert7105.down

private def s7169 : State := ⟨7169,7163,[7169,7168,7165,7166,7167,7164]⟩
private def xs7169 : List (Nat × Nat) := [(7104,5),(7107,3),(7108,4421),(7109,5),(7110,293),(7111,8017),(7112,5),(7113,17),(7114,5),(7115,397),(7116,101),(7117,5),(7120,13),(7119,37),(7118,5),(7121,5),(7122,5),(7125,3),(7126,29),(7123,5),(7124,5),(7127,5),(7132,1381),(7129,5),(7128,5),(7131,3),(7134,3),(7133,5),(7130,13),(7135,5),(7136,2473),(7137,5),(7140,3),(7139,13),(7138,5),(7141,5),(7142,5),(7143,29),(7144,5),(7147,5),(7146,5),(7149,3),(7148,5),(7151,5),(7150,17),(7145,5),(7154,17),(7153,5),(7152,13),(7155,3),(7156,569),(7157,5),(7158,157),(7159,5),(7160,2069),(7161,13),(7162,5),(7163,37),(7164,5),(7167,3),(7166,5),(7165,13),(7168,29),(7169,5)]
set_option maxRecDepth 40000 in
private def cert7169 : PLift (walkWitness s7105 xs7169 = some s7169) :=
  ⟨by decide +kernel⟩
private theorem p7169 : Prefix 7169 s7169.last (Used s7169) :=
  witnessPrefix (n:=7105) (s:=s7105) xs7169 p7105 cert7169.down

private def s7233 : State := ⟨7233,7227,[7233,7232,7231,7228,7229,7230]⟩
private def xs7233 : List (Nat × Nat) := [(7170,269),(7171,41),(7172,5),(7173,1481),(7174,5),(7177,5),(7176,5),(7179,3),(7178,5),(7175,17),(7180,5),(7181,17),(7182,5),(7185,3),(7184,17),(7183,5),(7186,5),(7187,5),(7190,17),(7189,317),(7188,5),(7191,3),(7192,5),(7193,61),(7194,5),(7195,2633),(7196,1997),(7197,5),(7198,17),(7199,5),(7200,13),(7201,29),(7202,5),(7207,709),(7204,5),(7203,5),(7206,3),(7209,3),(7208,5),(7205,101),(7210,5),(7211,109),(7212,5),(7213,13),(7214,5),(7215,17),(7216,97),(7217,5),(7218,13),(7219,5),(7220,53),(7221,41),(7222,5),(7223,349),(7224,5),(7225,113),(7226,13),(7227,5),(7230,3),(7229,29),(7228,5),(7231,5),(7232,5),(7233,2081)]
set_option maxRecDepth 40000 in
private def cert7233 : PLift (walkWitness s7169 xs7233 = some s7233) :=
  ⟨by decide +kernel⟩
private theorem p7233 : Prefix 7233 s7233.last (Used s7233) :=
  witnessPrefix (n:=7169) (s:=s7169) xs7233 p7169 cert7233.down

private def s7297 : State := ⟨7295,7291,[7295,7296,7293,7294,7297,7292]⟩
private def xs7297 : List (Nat × Nat) := [(7234,5),(7237,5),(7236,5),(7235,17),(7238,101),(7239,5),(7240,113),(7241,73),(7242,5),(7243,137),(7244,5),(7247,5),(7246,5),(7251,37),(7248,3),(7245,3),(7250,5),(7249,53),(7252,5),(7253,17),(7254,5),(7255,1129),(7258,17),(7257,353),(7256,5),(7259,7673),(7262,5),(7261,5),(7260,7321),(7263,3),(7264,5),(7265,13),(7266,17),(7267,5),(7268,37),(7269,5),(7270,13),(7271,29),(7272,5),(7273,53),(7274,5),(7275,229),(7278,3),(7277,13),(7276,5),(7281,337),(7280,797),(7279,137),(7282,5),(7283,13),(7284,5),(7287,3),(7286,5),(7289,13),(7288,5),(7291,5),(7290,13),(7285,5),(7292,13),(7297,17),(7294,5),(7293,5),(7296,3),(7295,13)]
set_option maxRecDepth 40000 in
private def cert7297 : PLift (walkWitness s7233 xs7297 = some s7297) :=
  ⟨by decide +kernel⟩
private theorem p7297 : Prefix 7297 s7297.last (Used s7297) :=
  witnessPrefix (n:=7233) (s:=s7233) xs7297 p7233 cert7297.down

private def s7361 : State := ⟨7361,7355,[7361,7360,7359,7358,7357,7356]⟩
private def xs7361 : List (Nat × Nat) := [(7298,3209),(7299,5),(7300,17),(7301,2837),(7302,5),(7303,41),(7304,5),(7305,37),(7308,3),(7307,2053),(7306,5),(7309,17),(7310,2389),(7311,37),(7312,5),(7313,97),(7314,5),(7315,61),(7318,37),(7317,101),(7316,5),(7321,13),(7320,17),(7319,109),(7322,5),(7325,853),(7324,3217),(7323,5),(7326,3),(7327,5),(7328,101),(7329,5),(7330,13),(7335,5),(7332,3),(7331,5),(7334,53),(7333,5),(7336,5),(7337,5),(7338,17),(7339,5),(7342,5),(7341,5),(7344,3),(7343,5),(7340,17),(7345,5),(7346,29),(7347,5),(7348,13),(7349,5),(7350,10069),(7351,17),(7352,5),(7353,113),(7354,5),(7355,17),(7356,13),(7357,5),(7358,29),(7359,5),(7360,73),(7361,13)]
set_option maxRecDepth 40000 in
private def cert7361 : PLift (walkWitness s7297 xs7361 = some s7361) :=
  ⟨by decide +kernel⟩
private theorem p7361 : Prefix 7361 s7361.last (Used s7361) :=
  witnessPrefix (n:=7297) (s:=s7297) xs7361 p7297 cert7361.down

private def s7425 : State := ⟨7425,7419,[7425,7424,7423,7420,7421,7422]⟩
private def xs7425 : List (Nat × Nat) := [(7362,5),(7365,3),(7366,2557),(7363,5),(7364,5),(7367,5),(7368,17),(7369,5),(7370,1093),(7371,277),(7372,5),(7375,2917),(7374,29),(7373,5),(7376,5),(7377,5),(7378,1621),(7379,5),(7380,137),(7381,197),(7382,5),(7383,241),(7384,5),(7385,17),(7386,1109),(7387,5),(7388,2357),(7389,5),(7392,3),(7391,5),(7390,1889),(7393,13),(7394,5),(7395,13),(7396,109),(7397,5),(7398,149),(7399,5),(7400,13),(7401,1669),(7402,5),(7403,293),(7404,5),(7407,3),(7406,5),(7405,17),(7408,653),(7409,5),(7410,97),(7411,4993),(7412,5),(7413,13),(7414,5),(7415,89),(7416,29),(7417,5),(7422,293),(7419,3),(7418,5),(7421,5),(7420,13),(7423,617),(7424,5),(7425,1153)]
set_option maxRecDepth 40000 in
private def cert7425 : PLift (walkWitness s7361 xs7425 = some s7425) :=
  ⟨by decide +kernel⟩
private theorem p7425 : Prefix 7425 s7425.last (Used s7425) :=
  witnessPrefix (n:=7361) (s:=s7361) xs7425 p7361 cert7425.down

private def s7489 : State := ⟨7489,7483,[7489,7490,7487,7486,7484,7485]⟩
private def xs7489 : List (Nat × Nat) := [(7426,13),(7427,5),(7430,13),(7429,1697),(7428,5),(7431,3),(7432,5),(7433,29),(7434,5),(7437,3),(7436,5),(7435,17),(7438,2081),(7439,5),(7440,17),(7443,3),(7444,5),(7441,661),(7442,5),(7445,13),(7448,37),(7447,61),(7446,5),(7449,3),(7452,3),(7451,5),(7450,113),(7455,5),(7458,3),(7457,41),(7454,5),(7453,5),(7456,5),(7459,1049),(7460,13),(7461,557),(7462,5),(7467,17),(7464,3),(7463,5),(7466,5),(7465,113),(7468,3881),(7469,5),(7470,17),(7471,1021),(7472,5),(7473,13),(7474,5),(7475,1861),(7476,8573),(7477,5),(7478,13),(7479,5),(7480,941),(7485,5),(7482,3),(7481,5),(7484,13),(7483,5),(7486,5),(7487,5),(7490,229),(7489,37)]
set_option maxRecDepth 40000 in
private def cert7489 : PLift (walkWitness s7425 xs7489 = some s7489) :=
  ⟨by decide +kernel⟩
private theorem p7489 : Prefix 7489 s7489.last (Used s7489) :=
  witnessPrefix (n:=7425) (s:=s7425) xs7489 p7425 cert7489.down

private def s7553 : State := ⟨7553,7547,[7553,7552,7551,7550,7548,7549]⟩
private def xs7553 : List (Nat × Nat) := [(7488,5),(7491,3),(7492,5),(7493,709),(7494,5),(7495,1289),(7496,37),(7497,5),(7498,61),(7499,5),(7500,313),(7501,233),(7502,5),(7503,29),(7504,5),(7505,109),(7506,73),(7507,5),(7508,17),(7509,5),(7512,3),(7511,5),(7510,853),(7513,17),(7514,5),(7515,53),(7518,3),(7517,2617),(7516,5),(7519,2677),(7520,29),(7521,17),(7522,5),(7523,3329),(7524,5),(7525,13),(7526,1213),(7527,5),(7528,2521),(7529,5),(7530,13),(7533,3),(7532,37),(7531,5),(7534,13),(7535,7673),(7538,29),(7537,13),(7536,5),(7539,3),(7540,41),(7541,293),(7542,5),(7543,13),(7544,5),(7547,5),(7546,5),(7549,13),(7548,5),(7545,3),(7550,5),(7551,13),(7552,5),(7553,4001)]
set_option maxRecDepth 40000 in
private def cert7553 : PLift (walkWitness s7489 xs7553 = some s7553) :=
  ⟨by decide +kernel⟩
private theorem p7553 : Prefix 7553 s7553.last (Used s7553) :=
  witnessPrefix (n:=7489) (s:=s7489) xs7553 p7489 cert7553.down

private def s7617 : State := ⟨7617,7611,[7617,7614,7613,7616,7615,7612]⟩
private def xs7617 : List (Nat × Nat) := [(7554,5),(7555,17),(7556,13),(7557,5),(7558,1489),(7559,5),(7560,241),(7561,29),(7562,5),(7563,10289),(7564,5),(7565,1153),(7566,173),(7567,5),(7568,53),(7569,5),(7570,37),(7573,13),(7572,1693),(7571,5),(7574,29),(7575,397),(7576,17),(7577,5),(7578,29),(7579,5),(7582,5),(7581,5),(7580,41),(7583,97),(7584,5),(7587,3),(7586,5),(7585,3557),(7588,13),(7589,5),(7590,13),(7591,53),(7592,5),(7593,17),(7594,5),(7595,13),(7596,1553),(7597,5),(7598,2029),(7599,5),(7600,449),(7601,37),(7602,5),(7603,13),(7604,5),(7607,5),(7606,5),(7605,17),(7608,3),(7609,5),(7610,17),(7611,229),(7612,5),(7615,17),(7616,13),(7613,5),(7614,5),(7617,3)]
set_option maxRecDepth 40000 in
private def cert7617 : PLift (walkWitness s7553 xs7617 = some s7617) :=
  ⟨by decide +kernel⟩
private theorem p7617 : Prefix 7617 s7617.last (Used s7617) :=
  witnessPrefix (n:=7553) (s:=s7553) xs7617 p7553 cert7617.down

private def s7681 : State := ⟨7681,7675,[7681,7680,7679,7678,7677,7676]⟩
private def xs7681 : List (Nat × Nat) := [(7620,3),(7619,61),(7618,5),(7621,5),(7622,5),(7623,17),(7624,5),(7627,5),(7626,5),(7625,97),(7630,5),(7629,761),(7628,5),(7631,5),(7632,5),(7633,2609),(7634,5),(7637,5),(7636,5),(7635,29),(7638,3),(7639,5),(7640,17),(7643,61),(7644,5),(7641,3),(7642,5),(7645,2377),(7648,521),(7647,29),(7646,5),(7649,17),(7650,2693),(7651,5657),(7652,5),(7655,41),(7654,13),(7653,5),(7656,3),(7657,5),(7660,6421),(7659,13),(7658,5),(7661,5),(7662,5),(7663,41),(7664,5),(7665,29),(7668,3),(7667,13),(7666,5),(7671,17),(7670,593),(7675,5),(7672,941),(7669,5),(7674,29),(7673,5),(7676,5),(7677,5),(7678,17),(7679,5),(7680,193),(7681,13)]
set_option maxRecDepth 40000 in
private def cert7681 : PLift (walkWitness s7617 xs7681 = some s7681) :=
  ⟨by decide +kernel⟩
private theorem p7681 : Prefix 7681 s7681.last (Used s7681) :=
  witnessPrefix (n:=7617) (s:=s7617) xs7681 p7617 cert7681.down

private def s7745 : State := ⟨7747,7739,[7747,7742,7741,7744,7743,7740]⟩
private def xs7745 : List (Nat × Nat) := [(7682,5),(7687,157),(7684,5),(7683,5),(7686,3),(7685,13),(7688,17),(7689,5),(7692,3),(7691,5),(7690,17),(7693,3673),(7694,5),(7695,17),(7696,149),(7697,5),(7698,521),(7699,5),(7700,409),(7701,97),(7702,5),(7703,2473),(7704,5),(7705,433),(7706,29),(7707,5),(7708,17),(7709,5),(7710,317),(7711,673),(7712,5),(7713,41),(7714,5),(7715,457),(7716,89),(7717,5),(7718,37),(7719,5),(7720,13),(7723,41),(7722,29),(7721,5),(7724,1777),(7725,13),(7726,2293),(7727,5),(7732,29),(7729,5),(7728,5),(7731,3),(7734,3),(7733,5),(7730,1033),(7735,5),(7736,881),(7737,5),(7738,13),(7739,5),(7740,8537),(7743,3),(7744,5),(7741,13),(7742,5),(7747,277)]
set_option maxRecDepth 40000 in
private def cert7745 : PLift (walkWitness s7681 xs7745 = some s7745) :=
  ⟨by decide +kernel⟩
private theorem p7745 : Prefix 7745 s7745.last (Used s7745) :=
  witnessPrefix (n:=7681) (s:=s7681) xs7745 p7681 cert7745.down

private def s7809 : State := ⟨7807,7803,[7807,7806,7809,7808,7805,7804]⟩
private def xs7809 : List (Nat × Nat) := [(7746,5),(7745,13),(7748,29),(7749,5),(7750,53),(7751,13),(7752,5),(7753,61),(7754,5),(7755,37),(7756,109),(7757,5),(7758,157),(7759,5),(7762,5),(7761,5),(7760,193),(7765,5),(7768,13),(7763,109),(7764,5),(7767,3),(7766,5),(7769,821),(7772,5),(7771,5),(7770,89),(7773,3),(7774,5),(7775,197),(7776,17),(7777,5),(7778,577),(7779,5),(7780,17),(7781,29),(7782,5),(7785,3),(7784,13),(7783,5),(7786,5),(7787,5),(7788,3637),(7789,5),(7790,13),(7791,137),(7792,5),(7793,17),(7794,5),(7795,41),(7800,5),(7797,3),(7796,5),(7799,29),(7798,5),(7801,5),(7802,5),(7803,13),(7804,5),(7805,89),(7808,8237),(7809,5),(7806,3),(7807,5)]
set_option maxRecDepth 40000 in
private def cert7809 : PLift (walkWitness s7745 xs7809 = some s7809) :=
  ⟨by decide +kernel⟩
private theorem p7809 : Prefix 7809 s7809.last (Used s7809) :=
  witnessPrefix (n:=7745) (s:=s7745) xs7809 p7745 cert7809.down

private def s7873 : State := ⟨7873,7867,[7873,7870,7871,7872,7869,7868]⟩
private def xs7873 : List (Nat × Nat) := [(7810,10993),(7811,13),(7812,5),(7813,313),(7814,5),(7815,3137),(7816,13),(7817,5),(7818,877),(7819,5),(7820,97),(7821,2833),(7822,5),(7823,37),(7824,5),(7825,73),(7826,2549),(7827,5),(7828,137),(7829,5),(7830,401),(7831,17),(7832,5),(7833,53),(7834,5),(7837,5),(7836,5),(7835,41),(7838,2741),(7839,5),(7840,229),(7841,5437),(7842,5),(7843,409),(7844,5),(7845,149),(7846,337),(7847,5),(7848,17),(7849,5),(7850,13),(7851,29),(7852,5),(7855,37),(7854,13),(7853,5),(7856,5),(7857,5),(7860,3),(7859,37),(7858,5),(7861,5),(7862,5),(7863,13),(7864,5),(7865,17),(7866,37),(7867,5),(7868,13),(7869,5),(7872,3),(7871,5),(7870,73),(7873,37)]
set_option maxRecDepth 40000 in
private def cert7873 : PLift (walkWitness s7809 xs7873 = some s7873) :=
  ⟨by decide +kernel⟩
private theorem p7873 : Prefix 7873 s7873.last (Used s7873) :=
  witnessPrefix (n:=7809) (s:=s7809) xs7873 p7809 cert7873.down

private def s7937 : State := ⟨7937,7931,[7937,7936,7935,7934,7932,7933]⟩
private def xs7937 : List (Nat × Nat) := [(7874,5),(7875,61),(7876,13),(7877,5),(7878,17),(7879,5),(7880,29),(7881,13),(7882,5),(7885,13),(7886,53),(7883,5),(7884,5),(7887,3),(7890,3),(7889,2657),(7888,5),(7891,5),(7892,5),(7897,41),(7894,5),(7893,5),(7896,3),(7895,997),(7898,13),(7899,5),(7900,4133),(7905,5),(7902,3),(7901,5),(7904,17),(7903,5),(7906,5),(7907,5),(7910,37),(7911,653),(7908,3),(7909,5),(7912,5),(7915,29),(7914,13),(7913,5),(7916,5),(7917,5),(7918,41),(7919,5),(7920,13),(7921,349),(7922,5),(7925,2137),(7924,61),(7923,5),(7926,3),(7927,5),(7928,13),(7929,5),(7930,4793),(7933,53),(7932,13),(7931,5),(7934,113),(7935,1553),(7936,61),(7937,5)]
set_option maxRecDepth 40000 in
private def cert7937 : PLift (walkWitness s7873 xs7937 = some s7937) :=
  ⟨by decide +kernel⟩
private theorem p7937 : Prefix 7937 s7937.last (Used s7937) :=
  witnessPrefix (n:=7873) (s:=s7873) xs7937 p7873 cert7937.down

private def s8001 : State := ⟨8001,7995,[8001,8000,7999,7998,7997,7996]⟩
private def xs8001 : List (Nat × Nat) := [(7938,29),(7939,5),(7940,37),(7941,13),(7942,5),(7943,157),(7944,5),(7945,6581),(7946,13),(7947,5),(7948,8269),(7949,5),(7950,17),(7953,3),(7952,3361),(7951,5),(7954,389),(7955,29),(7958,5981),(7957,6469),(7956,5),(7959,3),(7960,3697),(7963,13),(7962,17),(7961,5),(7966,61),(7965,8861),(7964,137),(7967,5),(7968,373),(7969,5),(7972,5),(7971,5),(7970,37),(7973,29),(7974,5),(7977,3),(7976,5),(7975,1409),(7978,13),(7979,5),(7980,13),(7981,5669),(7982,5),(7983,89),(7984,5),(7985,13),(7986,61),(7987,5),(7988,3793),(7989,5),(7990,3041),(7991,41),(7992,5),(7993,13),(7994,5),(7995,9613),(7996,29),(7997,5),(7998,13),(7999,5),(8000,41),(8001,17)]
set_option maxRecDepth 40000 in
private def cert8001 : PLift (walkWitness s7937 xs8001 = some s8001) :=
  ⟨by decide +kernel⟩
private theorem p8001 : Prefix 8001 s8001.last (Used s8001) :=
  witnessPrefix (n:=7937) (s:=s7937) xs8001 p7937 cert8001.down

private def s8065 : State := ⟨8065,8059,[8065,8066,8063,8064,8061,8062]⟩
private def xs8065 : List (Nat × Nat) := [(8002,5),(8005,89),(8004,173),(8003,5),(8006,5),(8007,5),(8008,37),(8009,5),(8012,5),(8011,5),(8010,13),(8013,3),(8014,5),(8015,53),(8016,113),(8017,5),(8018,17),(8019,5),(8020,4561),(8023,17),(8024,5),(8021,41),(8022,5),(8025,3),(8028,3),(8027,8293),(8026,5),(8029,137),(8032,5),(8031,5),(8030,17),(8033,3001),(8034,5),(8035,17),(8038,29),(8037,89),(8036,5),(8039,53),(8042,5),(8041,5),(8040,41),(8043,3),(8044,5),(8045,13),(8050,5),(8049,13),(8046,3),(8047,5),(8048,17),(8051,5),(8052,5),(8053,2657),(8054,5),(8055,1321),(8056,9157),(8057,5),(8058,13),(8059,5),(8062,5),(8061,5),(8064,3),(8063,5),(8066,5),(8065,193)]
set_option maxRecDepth 40000 in
private def cert8065 : PLift (walkWitness s8001 xs8065 = some s8065) :=
  ⟨by decide +kernel⟩
private theorem p8065 : Prefix 8065 s8065.last (Used s8065) :=
  witnessPrefix (n:=8001) (s:=s8001) xs8065 p8001 cert8065.down

private def s8129 : State := ⟨8129,8123,[8129,8128,8127,8126,8125,8124]⟩
private def xs8129 : List (Nat × Nat) := [(8060,5),(8067,17),(8068,53),(8069,5),(8072,5),(8071,5),(8070,13),(8073,3),(8074,5),(8077,5),(8076,5),(8075,13),(8078,4373),(8079,5),(8082,3),(8081,5),(8080,1049),(8083,269),(8084,5),(8085,173),(8086,17),(8087,5),(8088,37),(8089,5),(8090,73),(8091,1949),(8092,5),(8095,13),(8094,7457),(8093,5),(8096,5),(8097,5),(8098,53),(8099,5),(8100,29),(8101,2273),(8102,5),(8103,17),(8104,5),(8107,5),(8106,5),(8105,241),(8108,13),(8109,5),(8110,13),(8111,97),(8112,5),(8115,3),(8114,13),(8113,5),(8116,5),(8117,5),(8122,11173),(8119,5),(8118,5),(8121,3),(8120,53),(8123,569),(8124,5),(8125,37),(8126,101),(8127,5),(8128,13),(8129,5)]
set_option maxRecDepth 40000 in
private def cert8129 : PLift (walkWitness s8065 xs8129 = some s8129) :=
  ⟨by decide +kernel⟩
private theorem p8129 : Prefix 8129 s8129.last (Used s8129) :=
  witnessPrefix (n:=8065) (s:=s8065) xs8129 p8065 cert8129.down

private def s8193 : State := ⟨8193,8187,[8193,8192,8191,8190,8189,8188]⟩
private def xs8193 : List (Nat × Nat) := [(8130,4597),(8131,5857),(8132,5),(8133,17),(8134,5),(8137,5),(8136,5),(8135,13),(8140,5),(8139,6217),(8138,5),(8141,5),(8142,5),(8143,149),(8144,5),(8147,5),(8146,5),(8145,1181),(8148,3),(8149,5),(8150,17),(8151,53),(8152,5),(8153,1433),(8154,5),(8155,41),(8156,37),(8157,5),(8158,29),(8159,5),(8160,7177),(8161,89),(8162,5),(8163,73),(8164,5),(8167,5),(8166,5),(8169,3),(8168,5),(8171,5),(8170,17),(8165,5),(8172,13),(8175,3),(8174,13),(8173,5),(8176,5),(8177,5),(8178,173),(8179,5),(8180,13),(8183,29),(8182,197),(8181,5),(8184,3),(8185,2617),(8186,97),(8187,5),(8188,13),(8189,5),(8190,73),(8191,229),(8192,5),(8193,13)]
set_option maxRecDepth 40000 in
private def cert8193 : PLift (walkWitness s8129 xs8193 = some s8193) :=
  ⟨by decide +kernel⟩
private theorem p8193 : Prefix 8193 s8193.last (Used s8193) :=
  witnessPrefix (n:=8129) (s:=s8129) xs8193 p8129 cert8193.down

private def s8257 : State := ⟨8257,8251,[8257,8260,8255,8256,8252,8253]⟩
private def xs8257 : List (Nat × Nat) := [(8194,5),(8197,5),(8196,5),(8195,41),(8198,17),(8199,5),(8200,233),(8201,13),(8202,5),(8205,3),(8204,17),(8203,5),(8206,5),(8207,5),(8208,97),(8209,5),(8210,661),(8211,401),(8212,5),(8213,7213),(8214,5),(8217,3),(8216,5),(8215,29),(8218,73),(8219,5),(8220,2333),(8221,5749),(8222,5),(8223,3709),(8224,5),(8227,5),(8226,5),(8225,4253),(8228,113),(8229,5),(8230,37),(8231,401),(8232,5),(8233,617),(8234,5),(8235,17),(8236,37),(8237,5),(8242,2089),(8239,5),(8238,5),(8241,3),(8240,61),(8243,37),(8244,5),(8245,13),(8246,41),(8247,5),(8248,149),(8249,5),(8250,89),(8253,3),(8252,13),(8251,5),(8256,8581),(8255,17),(8260,5),(8257,937)]
set_option maxRecDepth 40000 in
private def cert8257 : PLift (walkWitness s8193 xs8257 = some s8257) :=
  ⟨by decide +kernel⟩
private theorem p8257 : Prefix 8257 s8257.last (Used s8257) :=
  witnessPrefix (n:=8193) (s:=s8193) xs8257 p8193 cert8257.down

private def s8321 : State := ⟨8321,8315,[8321,8318,8319,8320,8316,8317]⟩
private def xs8321 : List (Nat × Nat) := [(8254,5),(8259,101),(8258,5),(8261,5),(8262,5),(8263,73),(8264,5),(8265,3209),(8266,13),(8267,5),(8268,109),(8269,5),(8270,349),(8271,13),(8272,5),(8273,17),(8274,5),(8275,353),(8278,17),(8277,41),(8276,5),(8279,1049),(8280,53),(8281,457),(8282,5),(8283,97),(8284,5),(8285,7489),(8286,17),(8287,5),(8290,13),(8289,17),(8288,5),(8291,5),(8292,5),(8295,3),(8294,509),(8293,5),(8296,5),(8297,5),(8298,229),(8299,5),(8302,5),(8301,5),(8300,109),(8303,13),(8304,5),(8305,13),(8306,397),(8307,5),(8310,3),(8309,13),(8308,5),(8311,5),(8312,5),(8317,17),(8314,5),(8313,5),(8316,3),(8315,661),(8320,5),(8319,17),(8318,5),(8321,5)]
set_option maxRecDepth 40000 in
private def cert8321 : PLift (walkWitness s8257 xs8321 = some s8321) :=
  ⟨by decide +kernel⟩
private theorem p8321 : Prefix 8321 s8321.last (Used s8321) :=
  witnessPrefix (n:=8257) (s:=s8257) xs8321 p8257 cert8321.down

private def s8385 : State := ⟨8387,8379,[8387,8384,8383,8382,8381,8380]⟩
private def xs8385 : List (Nat × Nat) := [(8322,5),(8323,13),(8324,5),(8325,5653),(8326,2293),(8327,5),(8328,41),(8329,5),(8332,5),(8331,5),(8330,13),(8335,5),(8334,6569),(8333,5),(8336,5),(8337,5),(8338,101),(8339,5),(8340,193),(8341,17),(8342,5),(8345,109),(8344,257),(8343,5),(8346,3),(8347,5),(8348,10789),(8349,5),(8350,4673),(8351,173),(8352,5),(8355,3),(8354,113),(8353,5),(8356,5),(8357,5),(8358,17),(8359,5),(8360,41),(8361,29),(8362,5),(8363,53),(8364,5),(8367,3),(8366,5),(8365,197),(8368,13),(8369,5),(8370,13),(8371,17),(8372,5),(8373,29),(8374,5),(8375,13),(8376,137),(8377,5),(8378,37),(8379,5),(8380,97),(8381,8237),(8382,5),(8383,13),(8384,5),(8387,5)]
set_option maxRecDepth 40000 in
private def cert8385 : PLift (walkWitness s8321 xs8385 = some s8385) :=
  ⟨by decide +kernel⟩
private theorem p8385 : Prefix 8385 s8385.last (Used s8385) :=
  witnessPrefix (n:=8321) (s:=s8321) xs8385 p8321 cert8385.down

private def s8449 : State := ⟨8449,8443,[8449,8448,8447,8446,8445,8444]⟩
private def xs8449 : List (Nat × Nat) := [(8386,5),(8385,53),(8388,3),(8389,5),(8390,29),(8391,761),(8392,5),(8395,197),(8396,13),(8393,5),(8394,5),(8397,3),(8400,3),(8399,1933),(8398,5),(8401,5),(8402,5),(8405,13),(8404,17),(8403,5),(8406,3),(8407,5),(8410,37),(8409,41),(8408,5),(8411,5),(8412,5),(8413,61),(8414,5),(8415,37),(8416,53),(8417,5),(8420,13),(8419,229),(8418,5),(8421,3),(8422,5),(8425,97),(8426,17),(8423,5),(8424,5),(8427,3),(8428,89),(8429,5),(8432,5),(8431,5),(8430,29),(8433,3),(8434,5),(8435,13),(8438,293),(8437,2237),(8436,5),(8439,3),(8440,13),(8441,149),(8442,5),(8443,17),(8444,5),(8445,373),(8446,1901),(8447,5),(8448,13),(8449,5)]
set_option maxRecDepth 40000 in
private def cert8449 : PLift (walkWitness s8385 xs8449 = some s8449) :=
  ⟨by decide +kernel⟩
private theorem p8449 : Prefix 8449 s8449.last (Used s8449) :=
  witnessPrefix (n:=8385) (s:=s8385) xs8449 p8385 cert8449.down

private def s8513 : State := ⟨8513,8507,[8513,8512,8509,8508,8511,8510]⟩
private def xs8513 : List (Nat × Nat) := [(8450,677),(8451,41),(8452,5),(8453,13),(8454,5),(8455,73),(8456,17),(8457,5),(8458,37),(8459,5),(8460,17),(8461,13),(8462,5),(8463,1093),(8464,5),(8467,5),(8466,5),(8465,13),(8470,5),(8469,1453),(8468,5),(8471,5),(8472,5),(8473,17),(8474,5),(8477,5),(8476,5),(8475,137),(8478,3),(8479,5),(8480,701),(8483,13),(8482,41),(8481,5),(8484,3),(8485,61),(8486,109),(8487,5),(8490,3),(8489,17),(8488,5),(8491,5),(8492,5),(8495,29),(8494,37),(8493,5),(8496,3),(8497,5),(8498,181),(8499,5),(8500,13),(8501,389),(8502,5),(8503,509),(8504,5),(8505,13),(8506,29),(8507,5),(8510,73),(8511,17),(8508,3),(8509,5),(8512,5),(8513,13)]
set_option maxRecDepth 40000 in
private def cert8513 : PLift (walkWitness s8449 xs8513 = some s8513) :=
  ⟨by decide +kernel⟩
private theorem p8513 : Prefix 8513 s8513.last (Used s8513) :=
  witnessPrefix (n:=8449) (s:=s8449) xs8513 p8449 cert8513.down

private def s8577 : State := ⟨8577,8571,[8577,8576,8575,8574,8573,8572]⟩
private def xs8577 : List (Nat × Nat) := [(8514,5),(8515,269),(8516,8581),(8517,5),(8518,13),(8519,5),(8520,337),(8523,3),(8524,5),(8521,13),(8522,5),(8525,61),(8526,13),(8527,5),(8528,17),(8529,5),(8530,101),(8531,13),(8532,5),(8533,41),(8534,5),(8535,29),(8538,3),(8537,6389),(8536,5),(8539,37),(8540,101),(8541,17),(8542,5),(8543,157),(8544,5),(8545,17),(8546,61),(8547,5),(8550,3),(8549,11777),(8548,5),(8551,5),(8552,5),(8553,461),(8554,5),(8555,73),(8558,37),(8557,17),(8556,5),(8559,3),(8562,3),(8561,5),(8566,10193),(8563,5),(8560,13),(8565,5),(8564,13),(8567,5),(8572,17),(8569,5),(8568,5),(8571,3),(8570,157),(8573,317),(8574,5),(8575,17),(8576,29),(8577,5)]
set_option maxRecDepth 40000 in
private def cert8577 : PLift (walkWitness s8513 xs8577 = some s8577) :=
  ⟨by decide +kernel⟩
private theorem p8577 : Prefix 8577 s8577.last (Used s8577) :=
  witnessPrefix (n:=8513) (s:=s8513) xs8577 p8513 cert8577.down

private def s8641 : State := ⟨8641,8635,[8641,8640,8637,8636,8639,8638]⟩
private def xs8641 : List (Nat × Nat) := [(8578,13),(8579,5),(8582,5),(8581,5),(8580,113),(8583,3),(8584,5),(8587,5),(8586,5),(8589,3),(8588,5),(8591,5),(8590,13),(8585,5),(8592,13),(8593,29),(8594,5),(8595,109),(8596,13),(8597,5),(8598,53),(8599,5),(8600,37),(8601,73),(8602,5),(8607,197),(8604,3),(8603,5),(8606,5),(8605,37),(8610,5),(8613,3),(8608,101),(8609,5),(8612,5),(8611,5),(8614,5233),(8615,41),(8616,389),(8617,5),(8618,257),(8619,5),(8620,733),(8623,17),(8624,5),(8627,5),(8622,37),(8621,5),(8628,5),(8625,3),(8626,17),(8629,9341),(8630,13),(8631,101),(8632,5),(8633,4133),(8634,5),(8635,13),(8638,8093),(8639,5),(8636,13),(8637,5),(8640,3),(8641,101)]
set_option maxRecDepth 40000 in
private def cert8641 : PLift (walkWitness s8577 xs8641 = some s8641) :=
  ⟨by decide +kernel⟩
private theorem p8641 : Prefix 8641 s8641.last (Used s8641) :=
  witnessPrefix (n:=8577) (s:=s8577) xs8641 p8577 cert8641.down

private def s8705 : State := ⟨8705,8699,[8705,8704,8703,8702,8701,8700]⟩
private def xs8705 : List (Nat × Nat) := [(8642,5),(8643,13),(8644,5),(8645,193),(8648,73),(8647,13),(8646,5),(8649,3),(8650,137),(8651,29),(8652,5),(8653,11617),(8654,5),(8657,5),(8656,5),(8655,13),(8658,3),(8659,5),(8660,17),(8661,13),(8662,5),(8663,29),(8664,5),(8667,3),(8666,5),(8665,233),(8668,1621),(8669,5),(8670,353),(8671,97),(8672,5),(8673,8821),(8674,5),(8677,5),(8676,5),(8675,1741),(8678,13),(8679,5),(8680,29),(8681,17),(8682,5),(8685,3),(8684,281),(8683,5),(8686,5),(8687,5),(8688,41),(8689,5),(8692,5),(8691,5),(8694,3),(8693,5),(8690,13),(8695,5),(8696,277),(8697,5),(8698,17),(8699,5),(8700,13),(8701,73),(8702,5),(8703,397),(8704,5),(8705,11801)]
set_option maxRecDepth 40000 in
private def cert8705 : PLift (walkWitness s8641 xs8705 = some s8705) :=
  ⟨by decide +kernel⟩
private theorem p8705 : Prefix 8705 s8705.last (Used s8705) :=
  witnessPrefix (n:=8641) (s:=s8641) xs8705 p8641 cert8705.down

private def s8769 : State := ⟨8769,8763,[8769,8768,8767,8766,8764,8765]⟩
private def xs8769 : List (Nat × Nat) := [(8706,4129),(8707,5),(8708,13),(8709,5),(8712,3),(8711,5),(8710,17),(8713,353),(8714,5),(8715,17),(8716,4093),(8717,5),(8718,61),(8719,5),(8722,5),(8721,5),(8720,13),(8723,101),(8724,5),(8727,3),(8726,5),(8725,13),(8728,53),(8729,5),(8732,5),(8731,5),(8730,641),(8733,3),(8734,5),(8735,1741),(8736,11941),(8737,5),(8738,29),(8739,5),(8740,521),(8743,13),(8744,5),(8741,3733),(8742,5),(8745,3),(8746,10321),(8747,5),(8748,37),(8749,5),(8750,29),(8751,2089),(8752,5),(8755,1789),(8756,229),(8753,5),(8754,5),(8757,3),(8760,3),(8759,13),(8758,5),(8761,5),(8762,5),(8765,53),(8764,13),(8763,5),(8766,3),(8767,5),(8768,97),(8769,5)]
set_option maxRecDepth 40000 in
private def cert8769 : PLift (walkWitness s8705 xs8769 = some s8769) :=
  ⟨by decide +kernel⟩
private theorem p8769 : Prefix 8769 s8769.last (Used s8769) :=
  witnessPrefix (n:=8705) (s:=s8705) xs8769 p8705 cert8769.down

private def s8833 : State := ⟨8833,8827,[8833,8832,8831,8830,8829,8828]⟩
private def xs8833 : List (Nat × Nat) := [(8770,41),(8771,3581),(8772,5),(8773,13),(8774,5),(8775,317),(8776,4729),(8777,5),(8778,13),(8779,5),(8782,5),(8781,5),(8780,1997),(8785,5),(8784,37),(8783,5),(8786,5),(8787,5),(8788,7333),(8789,5),(8790,61),(8791,13),(8792,5),(8795,13),(8796,17),(8793,3),(8794,5),(8797,5),(8800,11953),(8799,17),(8798,5),(8801,5),(8802,5),(8805,3),(8806,6473),(8803,5),(8804,5),(8807,5),(8808,29),(8809,5),(8810,53),(8811,41),(8812,5),(8813,17),(8814,5),(8815,709),(8818,53),(8817,373),(8816,5),(8819,89),(8820,41),(8823,3),(8824,5),(8821,101),(8822,5),(8825,137),(8826,1601),(8827,5),(8828,37),(8829,5),(8830,13),(8831,7649),(8832,5),(8833,101)]
set_option maxRecDepth 40000 in
private def cert8833 : PLift (walkWitness s8769 xs8833 = some s8833) :=
  ⟨by decide +kernel⟩
private theorem p8833 : Prefix 8833 s8833.last (Used s8833) :=
  witnessPrefix (n:=8769) (s:=s8769) xs8833 p8769 cert8833.down

private def s8897 : State := ⟨8897,8891,[8897,8896,8893,8894,8892,8895]⟩
private def xs8897 : List (Nat × Nat) := [(8834,5),(8837,5),(8836,5),(8839,17),(8838,5),(8835,3),(8840,5),(8841,2689),(8842,5),(8843,13),(8844,5),(8845,3169),(8846,109),(8847,5),(8848,7829),(8849,5),(8850,617),(8851,13),(8852,5),(8853,3361),(8854,5),(8855,1193),(8856,13),(8857,5),(8860,13),(8859,181),(8858,5),(8861,5),(8862,5),(8863,53),(8864,5),(8865,37),(8866,29),(8867,5),(8868,17),(8869,5),(8870,173),(8871,661),(8872,5),(8873,89),(8874,5),(8875,257),(8876,11113),(8877,5),(8878,229),(8879,5),(8880,2441),(8881,17),(8882,5),(8883,29),(8884,5),(8885,17),(8888,13),(8887,149),(8886,5),(8889,3),(8890,13),(8895,5),(8892,3),(8891,5),(8894,241),(8893,5),(8896,5),(8897,5)]
set_option maxRecDepth 40000 in
private def cert8897 : PLift (walkWitness s8833 xs8897 = some s8897) :=
  ⟨by decide +kernel⟩
private theorem p8897 : Prefix 8897 s8897.last (Used s8897) :=
  witnessPrefix (n:=8833) (s:=s8833) xs8897 p8833 cert8897.down

private def s8961 : State := ⟨8961,8955,[8961,8958,8959,8960,8957,8956]⟩
private def xs8961 : List (Nat × Nat) := [(8898,17),(8899,5),(8902,5),(8901,5),(8900,61),(8905,5),(8908,29),(8903,13),(8904,5),(8907,3),(8906,5),(8909,37),(8910,3049),(8911,709),(8912,5),(8919,5),(8914,29),(8913,5),(8916,3),(8915,13),(8918,1733),(8921,5),(8920,13),(8917,653),(8922,41),(8925,3),(8928,3),(8927,89),(8924,5),(8923,5),(8926,5),(8929,17),(8932,5),(8931,5),(8934,3),(8933,5),(8930,149),(8935,5),(8936,17),(8937,5),(8938,2621),(8939,5),(8942,5),(8941,5),(8940,29),(8943,3),(8944,5),(8945,6397),(8946,53),(8947,5),(8950,149),(8949,173),(8948,5),(8951,5),(8952,5),(8953,17),(8954,5),(8955,13),(8956,577),(8957,5),(8960,2221),(8959,13),(8958,5),(8961,3)]
set_option maxRecDepth 40000 in
private def cert8961 : PLift (walkWitness s8897 xs8961 = some s8961) :=
  ⟨by decide +kernel⟩
private theorem p8961 : Prefix 8961 s8961.last (Used s8961) :=
  witnessPrefix (n:=8897) (s:=s8897) xs8961 p8897 cert8961.down

private def s9025 : State := ⟨9025,9019,[9025,9024,9023,9022,9021,9020]⟩
private def xs9025 : List (Nat × Nat) := [(8962,5),(8965,37),(8964,1913),(8963,5),(8966,5),(8967,5),(8968,13),(8969,5),(8970,17),(8971,197),(8972,5),(8973,13),(8974,5),(8975,41),(8976,37),(8977,5),(8978,317),(8979,5),(8982,3),(8981,5),(8980,13),(8983,37),(8984,5),(8985,229),(8986,13),(8987,5),(8988,929),(8989,5),(8992,5),(8991,5),(8994,3),(8993,5),(8990,53),(8995,5),(8996,1277),(8997,5),(8998,1933),(8999,5),(9000,17),(9001,2729),(9002,5),(9003,8317),(9004,5),(9005,337),(9006,241),(9007,5),(9012,13),(9009,3),(9008,5),(9011,5),(9010,29),(9013,61),(9014,5),(9015,7549),(9016,41),(9017,5),(9018,4733),(9019,5),(9020,13),(9021,17),(9022,5),(9023,61),(9024,5),(9025,13)]
set_option maxRecDepth 40000 in
private def cert9025 : PLift (walkWitness s8961 xs9025 = some s9025) :=
  ⟨by decide +kernel⟩
private theorem p9025 : Prefix 9025 s9025.last (Used s9025) :=
  witnessPrefix (n:=8961) (s:=s8961) xs9025 p8961 cert9025.down

private def s9089 : State := ⟨9089,9083,[9089,9090,9087,9086,9085,9084]⟩
private def xs9089 : List (Nat × Nat) := [(9026,1093),(9027,5),(9028,29),(9029,5),(9030,9181),(9031,109),(9032,5),(9033,13),(9034,5),(9035,101),(9036,1249),(9037,5),(9038,13),(9039,5),(9040,29),(9041,181),(9042,5),(9043,173),(9044,5),(9045,101),(9046,13),(9047,5),(9048,113),(9049,5),(9050,37),(9051,13),(9052,5),(9053,269),(9054,5),(9055,17),(9058,1493),(9057,7229),(9056,5),(9061,53),(9060,137),(9059,181),(9062,5),(9065,17),(9064,313),(9063,5),(9066,3),(9067,5),(9068,17),(9069,5),(9070,241),(9071,3089),(9072,5),(9075,3),(9074,53),(9073,5),(9076,5),(9077,5),(9078,601),(9079,5),(9082,5),(9081,5),(9080,37),(9083,13),(9084,5),(9085,13),(9086,29),(9087,5),(9090,3),(9089,13)]
set_option maxRecDepth 40000 in
private def cert9089 : PLift (walkWitness s9025 xs9089 = some s9089) :=
  ⟨by decide +kernel⟩
private theorem p9089 : Prefix 9089 s9089.last (Used s9089) :=
  witnessPrefix (n:=9025) (s:=s9025) xs9089 p9025 cert9089.down

private def s9153 : State := ⟨9151,9147,[9151,9152,9153,9150,9149,9148]⟩
private def xs9153 : List (Nat × Nat) := [(9088,5),(9091,5),(9092,5),(9097,4013),(9094,5),(9093,5),(9096,3),(9095,12637),(9098,109),(9099,5),(9100,397),(9101,3761),(9102,5),(9103,13),(9104,5),(9105,53),(9106,17),(9107,5),(9110,1277),(9111,13),(9108,3),(9109,5),(9112,5),(9113,761),(9114,5),(9115,29),(9116,13),(9117,5),(9118,37),(9119,5),(9120,1033),(9123,3),(9122,17),(9121,5),(9126,5393),(9127,5),(9124,5),(9129,13),(9128,5),(9125,17),(9130,5),(9133,13),(9132,1301),(9131,5),(9138,5),(9135,3),(9134,3581),(9137,5),(9136,5),(9141,13),(9142,5),(9139,5),(9140,17),(9145,5),(9144,61),(9143,5),(9146,5),(9147,5),(9148,41),(9149,5),(9150,13),(9153,3),(9152,17),(9151,5)]
set_option maxRecDepth 40000 in
private def cert9153 : PLift (walkWitness s9089 xs9153 = some s9153) :=
  ⟨by decide +kernel⟩
private theorem p9153 : Prefix 9153 s9153.last (Used s9153) :=
  witnessPrefix (n:=9089) (s:=s9089) xs9153 p9089 cert9153.down

private def s9217 : State := ⟨9217,9211,[9217,9216,9215,9214,9213,9212]⟩
private def xs9217 : List (Nat × Nat) := [(9154,337),(9155,13),(9156,29),(9157,5),(9158,53),(9159,5),(9160,1381),(9161,37),(9162,5),(9163,13),(9164,5),(9167,5),(9166,5),(9169,29),(9168,5),(9165,3),(9170,5),(9171,157),(9172,5),(9173,29),(9174,5),(9175,2801),(9176,13),(9177,5),(9178,97),(9179,5),(9180,41),(9181,13),(9182,5),(9183,433),(9184,5),(9185,29),(9186,149),(9187,5),(9192,421),(9189,3),(9188,5),(9191,5),(9190,17),(9193,6373),(9194,5),(9195,89),(9198,3),(9197,37),(9196,5),(9199,41),(9202,5),(9201,5),(9204,3),(9203,5),(9206,5),(9205,61),(9200,5),(9209,17),(9208,5),(9207,17),(9210,3),(9211,53),(9212,5),(9213,613),(9214,5),(9215,13),(9216,173),(9217,5)]
set_option maxRecDepth 40000 in
private def cert9217 : PLift (walkWitness s9153 xs9217 = some s9217) :=
  ⟨by decide +kernel⟩
private theorem p9217 : Prefix 9217 s9217.last (Used s9217) :=
  witnessPrefix (n:=9153) (s:=s9153) xs9217 p9153 cert9217.down

private def s9281 : State := ⟨9283,9275,[9283,9280,9279,9278,9277,9276]⟩
private def xs9281 : List (Nat × Nat) := [(9218,641),(9219,5),(9220,13),(9221,17),(9222,5),(9225,3),(9224,17),(9223,5),(9226,5),(9227,5),(9228,13),(9229,5),(9230,41),(9231,29),(9232,5),(9233,13),(9234,5),(9235,37),(9236,8089),(9237,5),(9238,17),(9239,5),(9240,269),(9241,13),(9242,5),(9243,29),(9244,5),(9247,5),(9246,5),(9245,13),(9248,149),(9249,5),(9250,277),(9253,3329),(9252,97),(9251,5),(9254,41),(9255,17),(9258,3),(9257,73),(9256,5),(9259,433),(9260,29),(9261,521),(9262,5),(9263,1289),(9264,5),(9267,3),(9266,5),(9265,37),(9268,8821),(9269,5),(9272,5),(9271,5),(9270,41),(9273,3),(9274,5),(9275,97),(9276,17),(9277,5),(9278,61),(9279,5),(9280,13),(9283,5261)]
set_option maxRecDepth 40000 in
private def cert9281 : PLift (walkWitness s9217 xs9281 = some s9281) :=
  ⟨by decide +kernel⟩
private theorem p9281 : Prefix 9281 s9281.last (Used s9281) :=
  witnessPrefix (n:=9217) (s:=s9217) xs9281 p9217 cert9281.down

private def s9345 : State := ⟨9343,9339,[9343,9344,9345,9342,9341,9340]⟩
private def xs9345 : List (Nat × Nat) := [(9284,5),(9281,6701),(9282,5),(9285,3),(9288,3),(9287,2341),(9286,5),(9289,13),(9290,1669),(9291,149),(9292,5),(9293,13),(9294,5),(9295,317),(9296,173),(9297,5),(9298,13),(9299,5),(9300,281),(9301,29),(9302,5),(9303,37),(9304,5),(9305,193),(9306,13),(9307,5),(9308,11437),(9309,5),(9310,17),(9311,13),(9312,5),(9313,509),(9314,5),(9315,5333),(9316,1009),(9317,5),(9318,29),(9319,5),(9322,5),(9321,5),(9320,5657),(9323,7873),(9324,5),(9325,5869),(9328,13),(9327,61),(9326,5),(9329,97),(9330,29),(9331,73),(9332,5),(9333,9181),(9334,5),(9335,137),(9336,229),(9337,5),(9338,101),(9339,5),(9340,17),(9341,7741),(9342,5),(9345,3),(9344,13),(9343,5)]
set_option maxRecDepth 40000 in
private def cert9345 : PLift (walkWitness s9281 xs9345 = some s9345) :=
  ⟨by decide +kernel⟩
private theorem p9345 : Prefix 9345 s9345.last (Used s9345) :=
  witnessPrefix (n:=9281) (s:=s9281) xs9345 p9281 cert9345.down

private def s9409 : State := ⟨9409,9403,[9409,9406,9407,9408,9405,9404]⟩
private def xs9409 : List (Nat × Nat) := [(9346,5),(9347,5),(9348,101),(9349,5),(9350,13),(9351,197),(9352,5),(9353,41),(9354,5),(9357,3),(9356,5),(9355,157),(9358,113),(9359,5),(9362,5),(9361,5),(9360,17),(9363,3),(9364,5),(9365,197),(9370,5),(9369,53),(9366,3),(9367,5),(9374,5),(9371,593),(9368,5),(9373,41),(9372,89),(9375,3),(9376,13),(9377,5),(9378,17),(9379,5),(9380,11057),(9383,17),(9382,37),(9381,5),(9384,3),(9385,41),(9386,1993),(9387,5),(9388,29),(9389,5),(9390,4217),(9391,17),(9392,5),(9393,53),(9394,5),(9395,17),(9396,449),(9397,5),(9400,17),(9399,61),(9398,5),(9401,5),(9402,5),(9403,181),(9404,5),(9405,29),(9408,3),(9407,17),(9406,5),(9409,37)]
set_option maxRecDepth 40000 in
private def cert9409 : PLift (walkWitness s9345 xs9409 = some s9409) :=
  ⟨by decide +kernel⟩
private theorem p9409 : Prefix 9409 s9409.last (Used s9409) :=
  witnessPrefix (n:=9345) (s:=s9345) xs9409 p9345 cert9409.down

private def s9473 : State := ⟨9471,9467,[9471,9472,9473,9470,9468,9469]⟩
private def xs9473 : List (Nat × Nat) := [(9410,13),(9411,829),(9412,5),(9413,2861),(9414,5),(9415,13),(9416,2081),(9417,5),(9418,4013),(9419,5),(9420,37),(9423,3),(9422,13),(9421,5),(9428,5),(9425,269),(9424,17),(9427,5),(9426,5),(9429,3),(9432,3),(9431,5),(9430,73),(9435,5),(9434,41),(9433,5),(9436,5),(9437,5),(9438,5297),(9439,5),(9440,149),(9441,13),(9442,5),(9443,229),(9444,5),(9445,7573),(9446,17),(9447,5),(9450,3),(9449,61),(9448,5),(9451,5),(9452,5),(9455,233),(9458,13),(9453,173),(9454,5),(9457,5),(9456,5),(9459,3),(9460,373),(9461,61),(9462,5),(9463,17),(9464,5),(9467,5),(9466,5),(9469,2617),(9468,5),(9465,3),(9470,5),(9473,13),(9472,10313),(9471,5)]
set_option maxRecDepth 40000 in
private def cert9473 : PLift (walkWitness s9409 xs9473 = some s9473) :=
  ⟨by decide +kernel⟩
private theorem p9473 : Prefix 9473 s9473.last (Used s9473) :=
  witnessPrefix (n:=9409) (s:=s9409) xs9473 p9409 cert9473.down

private def s9537 : State := ⟨9539,9531,[9539,9538,9535,9534,9533,9532]⟩
private def xs9537 : List (Nat × Nat) := [(9474,3),(9475,13),(9476,17),(9477,5),(9478,1789),(9479,5),(9480,13),(9483,3),(9484,5),(9481,13),(9482,5),(9485,17),(9488,29),(9487,13),(9486,5),(9489,3),(9490,2381),(9495,5),(9492,3),(9491,5),(9496,41),(9493,5),(9494,5),(9497,5),(9498,193),(9499,5),(9500,109),(9501,13),(9502,5),(9507,17),(9504,3),(9503,5),(9506,5),(9505,13),(9510,5),(9509,17),(9508,5),(9511,5),(9512,5),(9513,157),(9514,5),(9517,5),(9516,5),(9519,3),(9518,5),(9515,89),(9520,5),(9521,29),(9522,5),(9525,3),(9524,37),(9523,5),(9526,5),(9527,5),(9528,281),(9529,5),(9530,349),(9531,17),(9532,5),(9533,29),(9534,5),(9535,2593),(9538,13),(9539,5)]
set_option maxRecDepth 40000 in
private def cert9537 : PLift (walkWitness s9473 xs9537 = some s9537) :=
  ⟨by decide +kernel⟩
private theorem p9537 : Prefix 9537 s9537.last (Used s9537) :=
  witnessPrefix (n:=9473) (s:=s9473) xs9537 p9473 cert9537.down

private def s9601 : State := ⟨9601,9595,[9601,9600,9599,9598,9597,9596]⟩
private def xs9601 : List (Nat × Nat) := [(9536,29),(9537,5),(9540,3),(9541,1697),(9542,5),(9543,457),(9544,5),(9545,13),(9548,521),(9547,17),(9546,5),(9549,3),(9550,29),(9551,89),(9552,5),(9553,13),(9554,5),(9557,5),(9556,5),(9555,1093),(9558,3),(9559,5),(9560,397),(9561,17),(9562,5),(9565,12409),(9564,17),(9563,5),(9566,5),(9567,5),(9568,37),(9569,5),(9570,1181),(9571,13),(9572,5),(9573,2153),(9574,5),(9575,5557),(9576,109),(9577,5),(9578,17),(9579,5),(9580,2897),(9581,281),(9582,5),(9583,61),(9584,5),(9585,89),(9586,1433),(9587,5),(9590,13),(9589,41),(9588,5),(9591,3),(9592,5),(9593,929),(9594,5),(9595,17),(9596,5689),(9597,5),(9598,113),(9599,5),(9600,2221),(9601,1061)]
set_option maxRecDepth 40000 in
private def cert9601 : PLift (walkWitness s9537 xs9601 = some s9601) :=
  ⟨by decide +kernel⟩
private theorem p9601 : Prefix 9601 s9601.last (Used s9601) :=
  witnessPrefix (n:=9537) (s:=s9537) xs9601 p9537 cert9601.down

private def s9665 : State := ⟨9665,9659,[9665,9664,9663,9662,9661,9660]⟩
private def xs9665 : List (Nat × Nat) := [(9602,5),(9603,181),(9604,5),(9605,13),(9610,5),(9607,293),(9606,5),(9609,3),(9608,5),(9611,5),(9612,5),(9613,113),(9614,5),(9615,1613),(9616,17),(9617,5),(9618,13),(9619,5),(9620,29),(9623,41),(9622,13),(9621,5),(9624,3),(9625,2777),(9626,3257),(9627,5),(9630,3),(9629,257),(9628,5),(9631,5),(9632,5),(9633,17),(9634,5),(9635,53),(9636,13),(9637,5),(9638,661),(9639,5),(9640,41),(9641,97),(9642,5),(9645,3),(9644,2677),(9643,5),(9646,5),(9647,5),(9650,41),(9649,17),(9648,5),(9651,3),(9652,5),(9655,13),(9660,5),(9653,7),(9654,5),(9657,3),(9656,5),(9659,6329),(9658,5),(9661,5),(9662,5),(9663,17),(9664,5),(9665,12161)]
set_option maxRecDepth 40000 in
private def cert9665 : PLift (walkWitness s9601 xs9665 = some s9665) :=
  ⟨by decide +kernel⟩
private theorem p9665 : Prefix 9665 s9665.last (Used s9665) :=
  witnessPrefix (n:=9601) (s:=s9601) xs9665 p9601 cert9665.down

private def s9729 : State := ⟨9729,9723,[9729,9728,9725,9726,9727,9724]⟩
private def xs9729 : List (Nat × Nat) := [(9666,29),(9667,5),(9668,389),(9669,5),(9670,13),(9671,8573),(9672,5),(9673,37),(9674,5),(9675,13),(9678,3),(9677,29),(9676,5),(9679,13),(9680,17),(9681,41),(9682,5),(9683,13),(9684,5),(9685,109),(9688,229),(9687,13),(9686,5),(9689,17),(9692,5),(9691,5),(9690,193),(9693,3),(9694,5),(9695,29),(9696,13),(9697,5),(9698,421),(9699,5),(9700,1249),(9701,13),(9702,5),(9703,1097),(9704,5),(9705,61),(9706,733),(9707,5),(9714,5),(9709,13),(9708,5),(9711,3),(9710,53),(9713,29),(9712,41),(9717,73),(9716,5),(9715,37),(9718,13),(9719,5),(9720,2269),(9721,653),(9722,5),(9723,73),(9724,5),(9727,5),(9726,5),(9725,113),(9728,17),(9729,5)]
set_option maxRecDepth 40000 in
private def cert9729 : PLift (walkWitness s9665 xs9729 = some s9729) :=
  ⟨by decide +kernel⟩
private theorem p9729 : Prefix 9729 s9729.last (Used s9729) :=
  witnessPrefix (n:=9665) (s:=s9665) xs9729 p9665 cert9729.down

private def s9793 : State := ⟨9793,9787,[9793,9792,9791,9790,9789,9788]⟩
private def xs9793 : List (Nat × Nat) := [(9730,673),(9731,17),(9732,5),(9735,3),(9734,13),(9733,5),(9736,5),(9737,5),(9738,97),(9739,5),(9740,13),(9741,53),(9742,5),(9743,2909),(9744,5),(9745,197),(9746,137),(9747,5),(9748,13),(9749,5),(9752,5),(9751,5),(9754,3361),(9753,5),(9750,3),(9755,5),(9760,5),(9757,37),(9756,5),(9759,3),(9758,5),(9761,5),(9762,5),(9763,41),(9764,5),(9765,17),(9766,13),(9767,5),(9770,13),(9773,41),(9774,5),(9769,37),(9768,5),(9771,3),(9772,5),(9777,401),(9776,5),(9779,17),(9778,5),(9775,29),(9780,5),(9783,3),(9782,389),(9781,5),(9784,137),(9787,5),(9786,5),(9785,17),(9788,53),(9789,5),(9790,37),(9791,613),(9792,5),(9793,241)]
set_option maxRecDepth 40000 in
private def cert9793 : PLift (walkWitness s9729 xs9793 = some s9793) :=
  ⟨by decide +kernel⟩
private theorem p9793 : Prefix 9793 s9793.last (Used s9793) :=
  witnessPrefix (n:=9729) (s:=s9729) xs9793 p9729 cert9793.down

private def s9857 : State := ⟨9855,9851,[9855,9856,9857,9854,9853,9852]⟩
private def xs9857 : List (Nat × Nat) := [(9794,5),(9795,41),(9796,73),(9797,5),(9798,757),(9799,5),(9800,13),(9801,5741),(9802,5),(9803,17),(9804,5),(9805,13),(9806,9257),(9807,5),(9810,3),(9811,29),(9808,5),(9809,5),(9812,5),(9813,13),(9814,5),(9815,173),(9816,17),(9817,5),(9818,13),(9819,5),(9820,17),(9821,37),(9822,5),(9823,29),(9824,5),(9827,5),(9826,5),(9825,13),(9828,3),(9829,5),(9830,677),(9831,13),(9832,5),(9833,17),(9834,5),(9835,97),(9836,41),(9837,5),(9840,3),(9839,29),(9838,5),(9841,5),(9842,5),(9843,101),(9844,5),(9845,41),(9846,137),(9847,5),(9850,13),(9849,17),(9848,5),(9851,5),(9852,5),(9853,101),(9854,5),(9857,5),(9856,5),(9855,1009)]
set_option maxRecDepth 40000 in
private def cert9857 : PLift (walkWitness s9793 xs9857 = some s9857) :=
  ⟨by decide +kernel⟩
private theorem p9857 : Prefix 9857 s9857.last (Used s9857) :=
  witnessPrefix (n:=9793) (s:=s9793) xs9857 p9793 cert9857.down

private def s9921 : State := ⟨9921,9915,[9921,9922,9919,9918,9917,9916]⟩
private def xs9921 : List (Nat × Nat) := [(9858,3),(9859,5),(9860,269),(9863,13),(9864,5),(9861,3),(9862,5),(9865,29),(9870,5),(9867,3),(9866,5),(9869,41),(9868,5),(9871,5),(9872,5),(9875,877),(9878,53),(9873,17),(9874,5),(9877,5),(9876,5),(9879,3),(9882,3),(9881,5),(9880,29),(9883,2621),(9884,5),(9885,293),(9886,41),(9887,5),(9888,17),(9889,5),(9890,997),(9891,13),(9892,5),(9893,5381),(9894,5),(9895,37),(9896,13),(9897,5),(9898,29),(9899,5),(9900,53),(9901,17),(9902,5),(9903,109),(9904,5),(9905,17),(9906,3469),(9907,5),(9908,173),(9909,5),(9910,29),(9913,13),(9912,761),(9911,5),(9916,197),(9915,1609),(9914,73),(9917,5),(9918,17),(9919,5),(9922,5),(9921,5)]
set_option maxRecDepth 40000 in
private def cert9921 : PLift (walkWitness s9857 xs9921 = some s9921) :=
  ⟨by decide +kernel⟩
private theorem p9921 : Prefix 9921 s9921.last (Used s9921) :=
  witnessPrefix (n:=9857) (s:=s9857) xs9921 p9857 cert9921.down

private def s9985 : State := ⟨9985,9979,[9985,9984,9983,9980,9981,9982]⟩
private def xs9985 : List (Nat × Nat) := [(9920,1493),(9923,29),(9924,5),(9927,3),(9926,5),(9925,4201),(9928,13),(9929,5),(9930,13),(9931,149),(9932,5),(9935,101),(9934,13),(9933,5),(9936,3),(9937,5),(9938,37),(9939,5),(9942,3),(9941,5),(9940,89),(9943,269),(9944,5),(9947,5),(9946,5),(9945,181),(9948,3),(9949,5),(9950,3889),(9951,13229),(9952,5),(9953,53),(9954,5),(9957,3),(9956,5),(9955,13),(9960,5),(9961,13),(9958,5),(9959,5),(9962,5),(9965,13),(9964,181),(9963,5),(9966,3),(9967,5),(9968,29),(9969,5),(9970,241),(9971,2017),(9972,5),(9973,17),(9974,5),(9975,37),(9976,53),(9977,5),(9978,10273),(9979,5),(9982,5),(9981,5),(9980,4373),(9983,17),(9984,5),(9985,29)]
set_option maxRecDepth 40000 in
private def cert9985 : PLift (walkWitness s9921 xs9985 = some s9985) :=
  ⟨by decide +kernel⟩
private theorem p9985 : Prefix 9985 s9985.last (Used s9985) :=
  witnessPrefix (n:=9921) (s:=s9921) xs9985 p9921 cert9985.down

private def s10049 : State := ⟨10049,10043,[10049,10046,10047,10048,10045,10044]⟩
private def xs10049 : List (Nat × Nat) := [(9986,17),(9987,5),(9988,73),(9989,5),(9990,17),(9993,3),(9994,5),(9995,13),(9992,17),(9991,5),(9996,37),(9997,5),(10000,17),(9999,13),(9998,5),(10001,5),(10002,5),(10003,17),(10004,5),(10007,5),(10006,5),(10005,37),(10008,3),(10009,5),(10010,61),(10013,157),(10012,13),(10011,5),(10014,3),(10015,73),(10016,337),(10017,5),(10018,2549),(10019,5),(10020,17),(10021,13),(10022,5),(10023,229),(10024,5),(10025,1549),(10026,13),(10027,5),(10030,13),(10029,89),(10028,5),(10031,5),(10032,5),(10033,2753),(10034,5),(10035,541),(10036,149),(10037,5),(10038,8753),(10039,5),(10040,293),(10041,17),(10042,5),(10043,29),(10044,5),(10045,101),(10048,1277),(10047,1193),(10046,5),(10049,1777)]
set_option maxRecDepth 40000 in
private def cert10049 : PLift (walkWitness s9985 xs10049 = some s10049) :=
  ⟨by decide +kernel⟩
private theorem p10049 : Prefix 10049 s10049.last (Used s10049) :=
  witnessPrefix (n:=9985) (s:=s9985) xs10049 p9985 cert10049.down

private def s10113 : State := ⟨10111,10107,[10111,10112,10113,10110,10109,10108]⟩
private def xs10113 : List (Nat × Nat) := [(10050,41),(10051,97),(10052,5),(10055,313),(10054,29),(10053,5),(10056,3),(10057,5),(10058,17),(10059,5),(10060,13),(10061,73),(10062,5),(10065,3),(10064,13),(10063,5),(10066,5),(10067,5),(10074,5),(10071,3),(10068,3),(10069,5),(10070,853),(10073,6977),(10072,13),(10075,37),(10076,1597),(10077,5),(10078,13),(10079,5),(10080,37),(10081,173),(10082,5),(10083,4273),(10084,5),(10085,89),(10086,13),(10087,5),(10088,17),(10089,5),(10090,281),(10091,13),(10092,5),(10093,4493),(10094,5),(10097,5),(10096,5),(10099,241),(10098,5),(10095,3),(10100,5),(10101,29),(10102,5),(10103,2729),(10104,5),(10105,17),(10108,13),(10107,1013),(10106,5),(10109,181),(10110,577),(10113,3),(10112,29),(10111,5)]
set_option maxRecDepth 40000 in
private def cert10113 : PLift (walkWitness s10049 xs10113 = some s10113) :=
  ⟨by decide +kernel⟩
private theorem p10113 : Prefix 10113 s10113.last (Used s10113) :=
  witnessPrefix (n:=10049) (s:=s10049) xs10113 p10049 cert10113.down

private def s10177 : State := ⟨10177,10171,[10177,10176,10175,10174,10173,10172]⟩
private def xs10177 : List (Nat × Nat) := [(10114,17),(10117,5),(10116,5),(10119,3),(10118,5),(10115,3821),(10120,5),(10121,61),(10122,5),(10123,37),(10124,5),(10125,13),(10126,17),(10127,5),(10128,13417),(10129,5),(10130,13),(10131,1229),(10132,5),(10133,977),(10134,5),(10135,53),(10138,709),(10137,13),(10136,5),(10141,541),(10140,157),(10143,3),(10142,13),(10139,5),(10144,37),(10147,5),(10146,5),(10145,101),(10148,17),(10149,5),(10152,3),(10151,5),(10150,13),(10153,17),(10154,5),(10155,601),(10156,13),(10157,5),(10160,13),(10159,17),(10158,5),(10161,3),(10162,5),(10163,113),(10164,5),(10165,53),(10166,1913),(10167,5),(10170,3),(10169,3169),(10168,5),(10171,5),(10172,5),(10173,17),(10174,5),(10175,1381),(10176,2473),(10177,5)]
set_option maxRecDepth 40000 in
private def cert10177 : PLift (walkWitness s10113 xs10177 = some s10177) :=
  ⟨by decide +kernel⟩
private theorem p10177 : Prefix 10177 s10177.last (Used s10177) :=
  witnessPrefix (n:=10113) (s:=s10113) xs10177 p10113 cert10177.down

private def s10241 : State := ⟨10241,10235,[10241,10240,10237,10239,10238,10236]⟩
private def xs10241 : List (Nat × Nat) := [(10178,113),(10179,5),(10182,3),(10181,5),(10180,857),(10183,41),(10184,5),(10185,149),(10188,3),(10187,29),(10186,5),(10189,73),(10190,13),(10191,37),(10192,5),(10193,61),(10194,5),(10195,13),(10198,109),(10199,5),(10196,13),(10197,5),(10200,3),(10203,3),(10202,13),(10201,5),(10204,17),(10205,41),(10206,373),(10207,5),(10208,13),(10209,5),(10212,3),(10211,5),(10210,17),(10213,29),(10214,5),(10217,5),(10216,5),(10215,13),(10218,3),(10219,5),(10222,5),(10221,5),(10220,13),(10223,37),(10224,5),(10225,4561),(10226,6353),(10227,5),(10228,17),(10229,5),(10230,109),(10233,3),(10232,709),(10231,5),(10236,53),(10235,401),(10238,13),(10239,5),(10234,2897),(10237,5),(10240,13),(10241,17)]
set_option maxRecDepth 40000 in
private def cert10241 : PLift (walkWitness s10177 xs10241 = some s10241) :=
  ⟨by decide +kernel⟩
private theorem p10241 : Prefix 10241 s10241.last (Used s10241) :=
  witnessPrefix (n:=10177) (s:=s10177) xs10241 p10177 cert10241.down

private def s10305 : State := ⟨10305,10299,[10305,10300,10303,10304,10301,10302]⟩
private def xs10305 : List (Nat × Nat) := [(10242,5),(10243,61),(10244,5),(10245,17),(10246,29),(10247,5),(10250,17),(10253,13),(10248,29),(10249,5),(10252,5),(10251,5),(10254,3),(10255,13),(10260,5),(10257,3),(10256,5),(10263,5),(10258,277),(10259,5),(10262,5),(10261,5),(10264,13),(10265,37),(10268,97),(10267,13),(10266,5),(10269,3),(10270,157),(10271,37),(10272,5),(10273,13),(10274,5),(10275,17),(10276,113),(10277,5),(10278,617),(10279,5),(10280,73),(10281,13),(10282,5),(10285,2797),(10284,1249),(10283,5),(10286,5),(10287,5),(10288,5009),(10289,5),(10290,5237),(10291,113),(10292,5),(10293,7121),(10294,5),(10297,5),(10296,5),(10295,17),(10298,953),(10299,5),(10302,3),(10301,5),(10304,7333),(10303,5),(10300,13),(10305,5)]
set_option maxRecDepth 40000 in
private def cert10305 : PLift (walkWitness s10241 xs10305 = some s10305) :=
  ⟨by decide +kernel⟩
private theorem p10305 : Prefix 10305 s10305.last (Used s10305) :=
  witnessPrefix (n:=10241) (s:=s10241) xs10305 p10241 cert10305.down

private def s10369 : State := ⟨10369,10363,[10369,10370,10367,10366,10364,10365]⟩
private def xs10369 : List (Nat × Nat) := [(10306,1217),(10307,5),(10308,37),(10309,5),(10310,373),(10311,1489),(10312,5),(10313,17),(10314,5),(10315,61),(10316,29),(10317,5),(10318,1801),(10319,5),(10320,13),(10321,6661),(10322,5),(10323,3709),(10324,5),(10325,13),(10326,17),(10327,5),(10328,41),(10329,5),(10330,17),(10331,509),(10332,5),(10333,13),(10334,5),(10337,5),(10336,5),(10335,197),(10338,3),(10339,5),(10342,5),(10341,5),(10344,3),(10343,5),(10346,5),(10345,13),(10340,5),(10347,13),(10348,101),(10349,5),(10350,197),(10351,13),(10352,5),(10353,73),(10354,5),(10357,5),(10356,5),(10355,6653),(10358,29),(10359,5),(10360,17),(10361,449),(10362,5),(10365,3),(10364,61),(10363,5),(10366,5),(10367,5),(10370,13),(10369,11149)]
set_option maxRecDepth 40000 in
private def cert10369 : PLift (walkWitness s10305 xs10369 = some s10369) :=
  ⟨by decide +kernel⟩
private theorem p10369 : Prefix 10369 s10369.last (Used s10369) :=
  witnessPrefix (n:=10305) (s:=s10305) xs10369 p10305 cert10369.down

private def s10433 : State := ⟨10433,10427,[10433,10432,10431,10430,10429,10428]⟩
private def xs10433 : List (Nat × Nat) := [(10368,5),(10371,3),(10372,5),(10375,113),(10374,2549),(10373,5),(10376,5),(10377,5),(10378,41),(10379,5),(10380,73),(10381,17),(10382,5),(10383,1301),(10384,5),(10385,13),(10386,89),(10387,5),(10388,857),(10389,5),(10390,13),(10391,29),(10392,5),(10393,353),(10394,5),(10395,12973),(10398,3),(10397,13),(10396,5),(10399,569),(10400,53),(10401,257),(10402,5),(10403,13),(10404,5),(10405,11969),(10408,17),(10407,1429),(10406,5),(10409,13),(10410,41),(10411,13),(10412,5),(10413,37),(10414,5),(10415,17),(10416,13),(10417,5),(10418,277),(10419,5),(10420,29),(10423,149),(10424,5),(10421,53),(10422,5),(10425,3),(10426,61),(10427,5),(10428,17),(10429,5),(10430,53),(10431,137),(10432,5),(10433,2801)]
set_option maxRecDepth 40000 in
private def cert10433 : PLift (walkWitness s10369 xs10433 = some s10433) :=
  ⟨by decide +kernel⟩
private theorem p10433 : Prefix 10433 s10433.last (Used s10433) :=
  witnessPrefix (n:=10369) (s:=s10369) xs10433 p10369 cert10433.down

private def s10497 : State := ⟨10495,10491,[10495,10496,10497,10494,10492,10493]⟩
private def xs10497 : List (Nat × Nat) := [(10434,5),(10435,353),(10438,29),(10437,14341),(10436,5),(10441,13),(10440,89),(10439,1321),(10442,5),(10445,29),(10444,17),(10443,5),(10446,3),(10447,5),(10448,109),(10449,5),(10450,13),(10451,41),(10452,5),(10453,53),(10454,5),(10455,13),(10456,37),(10457,5),(10460,1097),(10459,41),(10458,5),(10461,3),(10462,5),(10463,13),(10464,5),(10467,3),(10466,5),(10465,17),(10468,1601),(10469,5),(10472,5),(10471,5),(10470,293),(10473,3),(10474,5),(10475,89),(10476,13),(10477,5),(10478,29),(10479,5),(10480,12553),(10481,13),(10482,5),(10483,17),(10484,5),(10487,5),(10486,5),(10485,829),(10488,3),(10489,5),(10490,29),(10493,17),(10492,37),(10491,5),(10494,3),(10497,3),(10496,5),(10495,17)]
set_option maxRecDepth 40000 in
private def cert10497 : PLift (walkWitness s10433 xs10497 = some s10497) :=
  ⟨by decide +kernel⟩
private theorem p10497 : Prefix 10497 s10497.last (Used s10497) :=
  witnessPrefix (n:=10433) (s:=s10433) xs10497 p10433 cert10497.down

private def s10561 : State := ⟨10561,10555,[10561,10558,10559,10560,10557,10556]⟩
private def xs10561 : List (Nat × Nat) := [(10498,13),(10499,5),(10500,17),(10501,41),(10502,5),(10503,13477),(10504,5),(10505,1117),(10506,53),(10507,5),(10508,181),(10509,5),(10510,7069),(10511,421),(10512,5),(10513,17),(10514,5),(10515,13),(10516,241),(10517,5),(10518,7481),(10519,5),(10520,13),(10525,5),(10522,29),(10521,5),(10524,3),(10523,5),(10526,5),(10527,5),(10528,13),(10529,5),(10530,17),(10531,137),(10532,5),(10533,13),(10534,5),(10537,5),(10536,5),(10535,29),(10538,61),(10539,5),(10540,421),(10541,13),(10542,5),(10543,13697),(10544,5),(10545,1993),(10546,13),(10547,5),(10548,29),(10549,5),(10550,101),(10551,17),(10552,5),(10553,2333),(10554,5),(10555,757),(10556,4517),(10557,5),(10560,3),(10559,101),(10558,5),(10561,5)]
set_option maxRecDepth 40000 in
private def cert10561 : PLift (walkWitness s10497 xs10561 = some s10561) :=
  ⟨by decide +kernel⟩
private theorem p10561 : Prefix 10561 s10561.last (Used s10561) :=
  witnessPrefix (n:=10497) (s:=s10497) xs10561 p10497 cert10561.down

private def s10625 : State := ⟨10625,10619,[10625,10624,10623,10622,10621,10620]⟩
private def xs10625 : List (Nat × Nat) := [(10562,5),(10563,317),(10564,5),(10565,29),(10566,457),(10567,5),(10568,17),(10569,5),(10570,569),(10571,4637),(10572,5),(10575,3),(10574,193),(10573,5),(10576,5),(10577,5),(10582,73),(10579,5),(10578,5),(10581,3),(10580,17),(10583,29),(10584,5),(10585,13),(10586,10513),(10587,5),(10588,229),(10589,5),(10590,109),(10593,3),(10592,13),(10591,5),(10594,6113),(10595,10433),(10596,7577),(10597,5),(10598,13),(10599,5),(10600,173),(10601,6449),(10602,5),(10605,3),(10606,13),(10603,5),(10604,5),(10607,5),(10610,293),(10609,8093),(10608,5),(10611,3),(10612,5),(10615,13),(10614,17),(10613,5),(10616,5),(10617,5),(10620,3),(10619,61),(10618,5),(10621,5),(10622,5),(10623,29),(10624,5),(10625,4909)]
set_option maxRecDepth 40000 in
private def cert10625 : PLift (walkWitness s10561 xs10625 = some s10625) :=
  ⟨by decide +kernel⟩
private theorem p10625 : Prefix 10625 s10625.last (Used s10625) :=
  witnessPrefix (n:=10561) (s:=s10561) xs10625 p10561 cert10625.down

private def s10689 : State := ⟨10689,10683,[10689,10688,10685,10686,10687,10684]⟩
private def xs10689 : List (Nat × Nat) := [(10626,293),(10627,5),(10628,7057),(10629,5),(10630,113),(10631,2609),(10632,5),(10633,97),(10634,5),(10635,29),(10636,17),(10637,5),(10640,577),(10641,37),(10638,3),(10639,5),(10642,5),(10647,7457),(10644,3),(10643,5),(10646,5),(10649,1361),(10648,5),(10645,29),(10650,5),(10651,101),(10652,5),(10653,17),(10654,5),(10655,313),(10656,41),(10657,5),(10658,13),(10659,5),(10660,5521),(10661,101),(10662,5),(10663,13),(10664,5),(10665,41),(10666,17),(10667,5),(10668,137),(10669,5),(10670,17),(10671,13),(10672,5),(10675,17),(10674,2237),(10673,5),(10676,5),(10677,5),(10678,37),(10679,5),(10680,173),(10681,29),(10682,5),(10683,17),(10684,5),(10687,5),(10686,5),(10685,1597),(10688,89),(10689,5)]
set_option maxRecDepth 40000 in
private def cert10689 : PLift (walkWitness s10625 xs10689 = some s10689) :=
  ⟨by decide +kernel⟩
private theorem p10689 : Prefix 10689 s10689.last (Used s10689) :=
  witnessPrefix (n:=10625) (s:=s10625) xs10689 p10625 cert10689.down

private def s10753 : State := ⟨10753,10747,[10753,10750,10751,10752,10749,10748]⟩
private def xs10753 : List (Nat × Nat) := [(10690,337),(10691,8629),(10692,5),(10693,29),(10694,5),(10695,53),(10698,3),(10697,7069),(10696,5),(10699,29),(10700,17),(10701,617),(10702,5),(10705,353),(10704,137),(10703,5),(10706,5),(10707,5),(10708,89),(10709,5),(10710,13),(10713,3),(10712,349),(10711,5),(10714,17),(10715,13),(10718,8117),(10717,53),(10716,5),(10719,3),(10720,8689),(10721,17),(10722,5),(10723,13),(10724,5),(10727,5),(10726,5),(10729,1229),(10728,5),(10725,3),(10730,5),(10731,61),(10732,5),(10735,29),(10734,2309),(10733,5),(10736,5),(10737,5),(10738,17),(10739,5),(10742,5),(10741,5),(10740,13),(10743,3),(10744,5),(10745,73),(10746,37),(10747,5),(10748,53),(10749,5),(10752,3),(10751,5),(10750,17),(10753,97)]
set_option maxRecDepth 40000 in
private def cert10753 : PLift (walkWitness s10689 xs10753 = some s10753) :=
  ⟨by decide +kernel⟩
private theorem p10753 : Prefix 10753 s10753.last (Used s10753) :=
  witnessPrefix (n:=10689) (s:=s10689) xs10753 p10689 cert10753.down

private def s10817 : State := ⟨10817,10811,[10817,10816,10812,10815,10814,10813]⟩
private def xs10817 : List (Nat × Nat) := [(10754,5),(10755,17),(10756,601),(10757,5),(10760,13),(10763,461),(10758,41),(10759,5),(10762,5),(10761,5),(10764,3),(10767,3),(10766,5),(10765,881),(10770,5),(10771,53),(10768,5),(10769,5),(10772,5),(10773,173),(10774,5),(10775,13),(10778,37),(10777,1997),(10776,5),(10779,3),(10780,13),(10781,149),(10782,5),(10783,37),(10784,5),(10785,17),(10788,3),(10787,13),(10786,5),(10793,5),(10790,29),(10789,5693),(10792,5),(10791,5),(10794,3),(10797,3),(10796,5),(10799,13),(10798,5),(10795,41),(10800,5),(10801,13),(10802,5),(10803,61),(10804,5),(10805,97),(10806,13),(10807,5),(10808,109),(10809,5),(10810,449),(10813,4733),(10814,5),(10815,1069),(10812,3),(10811,5),(10816,17),(10817,5)]
set_option maxRecDepth 40000 in
private def cert10817 : PLift (walkWitness s10753 xs10817 = some s10817) :=
  ⟨by decide +kernel⟩
private theorem p10817 : Prefix 10817 s10817.last (Used s10817) :=
  witnessPrefix (n:=10753) (s:=s10753) xs10817 p10753 cert10817.down

private def s10881 : State := ⟨10881,10875,[10881,10880,10879,10878,10877,10876]⟩
private def xs10881 : List (Nat × Nat) := [(10818,73),(10819,5),(10820,37),(10821,821),(10822,5),(10823,17),(10824,5),(10825,149),(10826,29),(10827,5),(10830,3),(10831,89),(10828,5),(10829,5),(10832,5),(10839,5),(10836,3),(10833,3),(10834,5),(10835,389),(10838,13),(10837,29),(10842,173),(10841,5),(10840,113),(10843,61),(10844,5),(10845,13),(10846,929),(10847,5),(10850,17),(10851,181),(10848,3),(10849,5),(10852,5),(10853,13),(10854,5),(10855,29),(10856,113),(10857,5),(10858,13),(10859,5),(10860,4357),(10861,41),(10862,5),(10863,37),(10864,5),(10865,1009),(10866,13),(10867,5),(10870,37),(10869,17),(10868,5),(10871,5),(10872,5),(10875,3),(10874,1753),(10873,5),(10876,5),(10877,5),(10878,1913),(10879,5),(10880,317),(10881,601)]
set_option maxRecDepth 40000 in
private def cert10881 : PLift (walkWitness s10817 xs10881 = some s10881) :=
  ⟨by decide +kernel⟩
private theorem p10881 : Prefix 10881 s10881.last (Used s10881) :=
  witnessPrefix (n:=10817) (s:=s10817) xs10881 p10817 cert10881.down

private def s10945 : State := ⟨10943,10939,[10943,10946,10945,10940,10941,10942]⟩
private def xs10945 : List (Nat × Nat) := [(10882,5),(10885,53),(10886,89),(10883,5),(10884,5),(10887,3),(10890,3),(10889,6949),(10888,5),(10891,5),(10892,5),(10895,3617),(10894,617),(10893,5),(10896,3),(10897,5),(10898,157),(10899,5),(10900,37),(10903,13),(10904,5),(10901,61),(10902,5),(10905,3),(10908,3),(10907,17),(10906,5),(10909,29),(10910,13),(10911,41),(10912,5),(10913,29),(10914,5),(10915,257),(10918,17),(10917,13),(10916,5),(10919,73),(10920,89),(10921,17),(10922,5),(10923,13),(10924,5),(10925,17),(10926,157),(10927,5),(10930,17),(10929,53),(10928,5),(10931,5),(10932,5),(10933,281),(10934,5),(10935,7993),(10936,13),(10937,5),(10938,17),(10939,5),(10942,5),(10941,5),(10940,197),(10945,5),(10946,173),(10943,5)]
set_option maxRecDepth 40000 in
private def cert10945 : PLift (walkWitness s10881 xs10945 = some s10945) :=
  ⟨by decide +kernel⟩
private theorem p10945 : Prefix 10945 s10945.last (Used s10945) :=
  witnessPrefix (n:=10881) (s:=s10881) xs10945 p10881 cert10945.down

private def s11009 : State := ⟨11009,11003,[11009,11008,11007,11006,11004,11005]⟩
private def xs11009 : List (Nat × Nat) := [(10944,5),(10947,3),(10948,3301),(10949,5),(10950,389),(10951,6121),(10952,5),(10955,13),(10954,17),(10953,5),(10956,3),(10957,5),(10960,29),(10959,53),(10958,5),(10961,5),(10962,5),(10965,3),(10968,3),(10963,41),(10964,5),(10967,5),(10966,5),(10969,17),(10970,13),(10971,29),(10972,5),(10975,101),(10974,13),(10973,5),(10976,5),(10977,5),(10978,3793),(10979,5),(10982,5),(10981,5),(10980,773),(10983,3),(10984,5),(10987,5),(10986,5),(10985,61),(10988,641),(10989,5),(10990,3209),(10993,4357),(10992,17),(10991,5),(10994,13),(10997,5),(10996,5),(10995,13),(10998,3),(10999,5),(11000,29),(11001,13),(11002,5),(11005,13),(11004,37),(11003,5),(11006,5),(11007,5),(11008,3137),(11009,5)]
set_option maxRecDepth 40000 in
private def cert11009 : PLift (walkWitness s10945 xs11009 = some s11009) :=
  ⟨by decide +kernel⟩
private theorem p11009 : Prefix 11009 s11009.last (Used s11009) :=
  witnessPrefix (n:=10945) (s:=s10945) xs11009 p10945 cert11009.down

private def s11073 : State := ⟨11073,11067,[11073,11072,11071,11068,11069,11070]⟩
private def xs11073 : List (Nat × Nat) := [(11010,17),(11011,37),(11012,5),(11013,53),(11014,5),(11017,5),(11016,5),(11015,8693),(11018,13),(11019,5),(11022,3),(11021,5),(11020,97),(11023,397),(11024,5),(11025,41),(11026,109),(11027,5),(11028,1429),(11029,5),(11030,5801),(11031,3041),(11032,5),(11037,17),(11034,3),(11033,5),(11036,5),(11035,53),(11038,5689),(11039,5),(11040,13),(11041,29),(11042,5),(11043,1297),(11044,5),(11047,5),(11046,5),(11045,229),(11050,5),(11049,1777),(11048,5),(11051,5),(11052,5),(11053,13),(11054,5),(11055,101),(11056,373),(11057,5),(11058,29),(11059,5),(11060,1733),(11061,13),(11062,5),(11065,73),(11064,101),(11063,5),(11066,5),(11067,5),(11070,3),(11069,29),(11068,5),(11071,5),(11072,5),(11073,2789)]
set_option maxRecDepth 40000 in
private def cert11073 : PLift (walkWitness s11009 xs11073 = some s11073) :=
  ⟨by decide +kernel⟩
private theorem p11073 : Prefix 11073 s11073.last (Used s11073) :=
  witnessPrefix (n:=11009) (s:=s11009) xs11073 p11009 cert11073.down

private def s11137 : State := ⟨11137,11131,[11137,11136,11135,11134,11133,11132]⟩
private def xs11137 : List (Nat × Nat) := [(11074,5),(11075,41),(11076,673),(11077,5),(11078,17),(11079,5),(11080,4201),(11081,809),(11082,5),(11083,73),(11084,5),(11085,37),(11088,3),(11087,9733),(11086,5),(11091,13),(11090,17),(11095,5),(11092,433),(11089,5),(11094,29),(11093,5),(11096,5),(11097,5),(11098,89),(11099,5),(11100,13),(11101,7001),(11102,5),(11105,17),(11104,13),(11103,5),(11106,3),(11107,5),(11108,17),(11109,5),(11110,73),(11113,53),(11112,13),(11111,5),(11118,5),(11115,3),(11114,409),(11117,5),(11116,5),(11119,8209),(11120,769),(11121,1013),(11122,5),(11123,149),(11124,5),(11125,17),(11126,13),(11127,5),(11128,29),(11129,5),(11132,5),(11131,5),(11130,13),(11133,3),(11134,5),(11135,109),(11136,1861),(11137,5)]
set_option maxRecDepth 40000 in
private def cert11137 : PLift (walkWitness s11073 xs11137 = some s11137) :=
  ⟨by decide +kernel⟩
private theorem p11137 : Prefix 11137 s11137.last (Used s11137) :=
  witnessPrefix (n:=11073) (s:=s11073) xs11137 p11073 cert11137.down

private def s11201 : State := ⟨11201,11195,[11201,11202,11199,11198,11197,11196]⟩
private def xs11201 : List (Nat × Nat) := [(11138,197),(11139,5),(11140,233),(11141,353),(11142,5),(11143,3557),(11144,5),(11145,29),(11146,17),(11147,5),(11148,41),(11149,5),(11150,12433),(11153,197),(11152,37),(11151,5),(11154,3),(11157,3),(11156,5),(11155,73),(11158,15373),(11159,5),(11160,15473),(11161,12097),(11162,5),(11163,17),(11164,5),(11165,13),(11166,101),(11167,5),(11168,229),(11169,5),(11170,13),(11173,17),(11172,2417),(11171,5),(11174,13),(11175,241),(11176,17),(11177,5),(11178,13),(11179,5),(11180,17),(11181,953),(11182,5),(11183,13),(11184,5),(11187,3),(11186,5),(11185,29),(11190,5),(11189,37),(11188,5),(11191,5),(11192,5),(11193,17),(11194,5),(11195,53),(11196,13),(11197,5),(11198,41),(11199,5),(11202,3),(11201,5)]
set_option maxRecDepth 40000 in
private def cert11201 : PLift (walkWitness s11137 xs11201 = some s11201) :=
  ⟨by decide +kernel⟩
private theorem p11201 : Prefix 11201 s11201.last (Used s11201) :=
  witnessPrefix (n:=11137) (s:=s11137) xs11201 p11137 cert11201.down

private def s11265 : State := ⟨11265,11259,[11265,11264,11263,11260,11261,11262]⟩
private def xs11265 : List (Nat × Nat) := [(11206,193),(11203,5),(11200,37),(11205,5),(11204,269),(11207,5),(11208,1657),(11209,5),(11210,17),(11211,109),(11212,5),(11213,181),(11214,5),(11215,29),(11216,137),(11217,5),(11220,3),(11221,9949),(11218,5),(11219,5),(11222,5),(11227,113),(11224,5),(11223,5),(11226,3),(11229,3),(11228,5),(11225,13),(11230,5),(11231,17),(11232,5),(11233,37),(11234,5),(11235,13),(11238,3),(11237,1697),(11236,5),(11239,13),(11240,157),(11241,1193),(11242,5),(11243,13),(11244,5),(11245,857),(11248,101),(11247,13),(11246,5),(11249,41),(11252,5),(11251,5),(11254,13),(11253,5),(11250,3),(11255,5),(11256,13),(11257,5),(11262,229),(11259,3),(11258,5),(11261,5),(11260,13),(11263,41),(11264,5),(11265,17)]
set_option maxRecDepth 40000 in
private def cert11265 : PLift (walkWitness s11201 xs11265 = some s11265) :=
  ⟨by decide +kernel⟩
private theorem p11265 : Prefix 11265 s11265.last (Used s11265) :=
  witnessPrefix (n:=11201) (s:=s11201) xs11265 p11201 cert11265.down

private def s11329 : State := ⟨11329,11323,[11329,11328,11327,11326,11324,11325]⟩
private def xs11329 : List (Nat × Nat) := [(11266,797),(11267,5),(11270,17),(11269,37),(11268,5),(11271,3),(11272,5),(11273,29),(11274,5),(11275,229),(11276,89),(11277,5),(11278,17),(11279,5),(11280,41),(11281,313),(11282,5),(11283,4273),(11284,5),(11287,5),(11286,5),(11285,4337),(11288,109),(11289,5),(11290,29),(11291,61),(11292,5),(11293,113),(11294,5),(11295,13),(11296,2713),(11297,5),(11298,2069),(11299,5),(11300,13),(11301,37),(11302,5),(11303,2297),(11304,5),(11307,3),(11306,5),(11305,593),(11308,29),(11309,5),(11312,5),(11311,5),(11310,317),(11313,3),(11314,5),(11315,829),(11316,17),(11317,5),(11318,617),(11319,5),(11320,109),(11321,13),(11322,5),(11325,3),(11324,373),(11323,5),(11326,5),(11327,5),(11328,3001),(11329,5)]
set_option maxRecDepth 40000 in
private def cert11329 : PLift (walkWitness s11265 xs11329 = some s11329) :=
  ⟨by decide +kernel⟩
private theorem p11329 : Prefix 11329 s11329.last (Used s11329) :=
  witnessPrefix (n:=11265) (s:=s11265) xs11329 p11265 cert11329.down

private def s11393 : State := ⟨11395,11387,[11395,11392,11391,11388,11389,11390]⟩
private def xs11393 : List (Nat × Nat) := [(11332,5),(11331,5),(11330,29),(11333,37),(11334,5),(11335,197),(11338,17),(11337,37),(11336,5),(11339,1721),(11342,5),(11341,5),(11340,61),(11343,3),(11344,5),(11345,521),(11346,17),(11347,5),(11348,29),(11349,5),(11350,17),(11353,241),(11352,41),(11351,5),(11358,5),(11355,3),(11354,1613),(11357,5),(11356,5),(11359,9029),(11360,13),(11365,5),(11364,13),(11361,3),(11362,5),(11363,17),(11366,5),(11367,5),(11368,101),(11369,5),(11370,6637),(11371,457),(11372,5),(11373,13),(11374,5),(11375,37),(11376,1453),(11377,5),(11378,13),(11379,5),(11380,17),(11381,37),(11382,5),(11385,3),(11386,13),(11383,5),(11384,5),(11387,5),(11390,10601),(11389,137),(11388,5),(11391,3),(11392,5),(11395,13)]
set_option maxRecDepth 40000 in
private def cert11393 : PLift (walkWitness s11329 xs11393 = some s11393) :=
  ⟨by decide +kernel⟩
private theorem p11393 : Prefix 11393 s11393.last (Used s11393) :=
  witnessPrefix (n:=11329) (s:=s11329) xs11393 p11329 cert11393.down

private def s11457 : State := ⟨11457,11451,[11457,11456,11453,11454,11455,11452]⟩
private def xs11457 : List (Nat × Nat) := [(11394,2081),(11393,5),(11396,5),(11397,5),(11400,3),(11399,1949),(11398,5),(11401,5),(11402,5),(11403,41),(11404,5),(11407,5),(11406,5),(11405,29),(11408,13),(11409,5),(11412,3),(11411,5),(11410,349),(11413,41),(11414,5),(11417,5),(11416,5),(11415,241),(11418,3),(11419,5),(11420,89),(11421,113),(11422,5),(11423,6553),(11424,5),(11425,13),(11428,17),(11427,193),(11426,5),(11429,7213),(11430,13),(11431,17),(11432,5),(11437,61),(11434,5),(11433,5),(11436,3),(11439,3),(11438,5),(11441,5),(11440,10457),(11435,5),(11442,109),(11443,13),(11444,5),(11445,257),(11448,3),(11447,17),(11446,5),(11449,13),(11450,6469),(11451,13),(11452,5),(11455,389),(11454,37),(11453,5),(11456,5),(11457,5)]
set_option maxRecDepth 40000 in
private def cert11457 : PLift (walkWitness s11393 xs11457 = some s11457) :=
  ⟨by decide +kernel⟩
private theorem p11457 : Prefix 11457 s11457.last (Used s11457) :=
  witnessPrefix (n:=11393) (s:=s11393) xs11457 p11393 cert11457.down

private def s11521 : State := ⟨11521,11515,[11521,11520,11519,11518,11517,11516]⟩
private def xs11521 : List (Nat × Nat) := [(11460,3),(11459,53),(11458,5),(11461,5),(11462,5),(11463,61),(11464,5),(11465,17),(11466,277),(11467,5),(11468,1109),(11469,5),(11470,1733),(11473,13),(11474,5),(11471,17),(11472,5),(11475,3),(11476,29),(11477,5),(11478,557),(11479,5),(11480,241),(11483,149),(11482,10477),(11481,5),(11484,3),(11485,41),(11486,17),(11487,5),(11490,3),(11489,13),(11488,5),(11491,5),(11492,5),(11493,29),(11494,5),(11495,13),(11500,5),(11497,2909),(11496,5),(11499,3),(11498,5),(11501,5),(11502,5),(11503,13),(11504,5),(11505,29),(11506,97),(11507,5),(11508,13),(11509,5),(11512,5),(11511,5),(11510,3449),(11513,17),(11514,5),(11515,661),(11516,13),(11517,5),(11518,197),(11519,5),(11520,17),(11521,13)]
set_option maxRecDepth 40000 in
private def cert11521 : PLift (walkWitness s11457 xs11521 = some s11521) :=
  ⟨by decide +kernel⟩
private theorem p11521 : Prefix 11521 s11521.last (Used s11521) :=
  witnessPrefix (n:=11457) (s:=s11457) xs11521 p11457 cert11521.down

private def s11585 : State := ⟨11583,11579,[11583,11584,11587,11582,11581,11580]⟩
private def xs11585 : List (Nat × Nat) := [(11522,5),(11523,37),(11524,5),(11525,1609),(11526,41),(11527,5),(11528,11257),(11529,5),(11530,2689),(11535,5),(11532,3),(11531,5),(11534,373),(11533,5),(11536,5),(11537,5),(11538,109),(11539,5),(11540,193),(11541,1033),(11542,5),(11543,53),(11544,5),(11545,173),(11548,349),(11547,73),(11546,5),(11549,8861),(11550,17),(11551,29),(11552,5),(11553,337),(11554,5),(11555,13),(11556,1381),(11557,5),(11558,41),(11559,5),(11560,13),(11565,5),(11562,3),(11561,5),(11564,13),(11563,5),(11566,5),(11567,5),(11568,13),(11569,5),(11570,101),(11571,17),(11572,5),(11573,13),(11574,5),(11575,181),(11578,89),(11579,5),(11576,13),(11577,5),(11580,3),(11581,13),(11582,5),(11587,29),(11584,5),(11583,5)]
set_option maxRecDepth 40000 in
private def cert11585 : PLift (walkWitness s11521 xs11585 = some s11585) :=
  ⟨by decide +kernel⟩
private theorem p11585 : Prefix 11585 s11585.last (Used s11585) :=
  witnessPrefix (n:=11521) (s:=s11521) xs11585 p11521 cert11585.down

private def s11649 : State := ⟨11649,11643,[11649,11648,11645,11646,11647,11644]⟩
private def xs11649 : List (Nat × Nat) := [(11586,3),(11585,13),(11590,5),(11591,4157),(11588,5),(11589,5),(11592,3),(11593,5233),(11594,5),(11595,5701),(11596,53),(11597,5),(11598,89),(11599,5),(11602,5),(11601,5),(11600,17),(11603,13),(11604,5),(11605,17),(11606,233),(11607,5),(11608,41),(11609,5),(11612,5),(11611,5),(11614,181),(11613,5),(11610,3),(11615,5),(11616,1481),(11617,5),(11618,17),(11619,5),(11620,13),(11621,29),(11622,5),(11625,3),(11624,13),(11623,5),(11626,5),(11627,5),(11628,317),(11629,5),(11630,613),(11631,13933),(11632,5),(11633,13),(11634,5),(11635,17),(11640,5),(11637,3),(11636,5),(11639,5657),(11638,5),(11641,5),(11642,5),(11643,293),(11644,5),(11647,5),(11646,5),(11645,13),(11648,409),(11649,5)]
set_option maxRecDepth 40000 in
private def cert11649 : PLift (walkWitness s11585 xs11649 = some s11649) :=
  ⟨by decide +kernel⟩
private theorem p11649 : Prefix 11649 s11649.last (Used s11649) :=
  witnessPrefix (n:=11585) (s:=s11585) xs11649 p11585 cert11649.down

private def s11713 : State := ⟨11715,11707,[11715,11712,11711,11710,11708,11709]⟩
private def xs11713 : List (Nat × Nat) := [(11650,29),(11651,13),(11652,5),(11653,6317),(11654,5),(11657,5),(11656,5),(11655,17),(11658,3),(11659,5),(11662,5),(11661,5),(11660,101),(11663,29),(11664,5),(11665,613),(11668,13),(11667,2297),(11666,5),(11669,61),(11672,5),(11671,5),(11670,37),(11673,3),(11674,5),(11675,149),(11678,17),(11677,97),(11676,5),(11679,3),(11680,109),(11681,41),(11682,5),(11683,157),(11684,5),(11685,13),(11686,17),(11687,5),(11692,109),(11689,5),(11688,5),(11691,3),(11690,15629),(11695,5),(11694,233),(11693,5),(11696,5),(11697,5),(11698,13),(11699,5),(11700,97),(11701,337),(11702,5),(11703,13),(11704,5),(11707,5),(11706,5),(11709,3),(11708,5),(11705,4801),(11710,5),(11711,13),(11712,5),(11715,3)]
set_option maxRecDepth 40000 in
private def cert11713 : PLift (walkWitness s11649 xs11713 = some s11713) :=
  ⟨by decide +kernel⟩
private theorem p11713 : Prefix 11713 s11713.last (Used s11713) :=
  witnessPrefix (n:=11649) (s:=s11649) xs11713 p11649 cert11713.down

private def s11777 : State := ⟨11777,11771,[11777,11776,11773,11774,11775,11772]⟩
private def xs11777 : List (Nat × Nat) := [(11714,197),(11713,5),(11716,5),(11717,5),(11718,61),(11719,5),(11720,17),(11721,89),(11722,5),(11723,1061),(11724,5),(11725,29),(11726,2153),(11727,5),(11728,389),(11729,5),(11730,2729),(11731,41),(11732,5),(11733,193),(11734,5),(11735,1301),(11736,4933),(11737,5),(11740,37),(11739,73),(11738,5),(11741,5),(11742,5),(11743,269),(11744,5),(11745,37),(11746,3457),(11747,5),(11750,29),(11749,13),(11748,5),(11751,3),(11752,5),(11755,41),(11754,13),(11753,5),(11756,5),(11757,5),(11758,17),(11759,5),(11760,113),(11761,1321),(11762,5),(11763,13),(11764,5),(11767,5),(11766,5),(11765,29),(11768,17),(11769,5),(11772,3),(11771,5),(11770,17),(11775,5),(11774,17),(11773,5),(11776,5),(11777,5)]
set_option maxRecDepth 40000 in
private def cert11777 : PLift (walkWitness s11713 xs11777 = some s11777) :=
  ⟨by decide +kernel⟩
private theorem p11777 : Prefix 11777 s11777.last (Used s11777) :=
  witnessPrefix (n:=11713) (s:=s11713) xs11777 p11713 cert11777.down

private def s11841 : State := ⟨11841,11835,[11841,11838,11839,11842,11837,11836]⟩
private def xs11841 : List (Nat × Nat) := [(11778,53),(11779,5),(11780,461),(11781,13),(11782,5),(11783,29),(11784,5),(11787,3),(11786,5),(11791,89),(11788,5),(11789,5),(11790,409),(11785,5),(11794,1201),(11793,5),(11796,3),(11797,5),(11798,293),(11795,13),(11792,37),(11799,5),(11800,1489),(11801,137),(11802,5),(11803,277),(11804,5),(11805,17),(11806,12421),(11807,5),(11808,53),(11809,5),(11810,89),(11811,173),(11812,5),(11813,41),(11814,5),(11815,13),(11818,2861),(11819,5),(11816,17),(11817,5),(11820,3),(11821,2221),(11822,5),(11827,3301),(11824,5),(11823,5),(11826,3),(11825,17),(11828,769),(11829,5),(11832,3),(11831,5),(11830,53),(11833,109),(11834,5),(11835,677),(11836,1117),(11837,5),(11842,12161),(11839,5),(11838,5),(11841,3)]
set_option maxRecDepth 40000 in
private def cert11841 : PLift (walkWitness s11777 xs11841 = some s11841) :=
  ⟨by decide +kernel⟩
private theorem p11841 : Prefix 11841 s11841.last (Used s11841) :=
  witnessPrefix (n:=11777) (s:=s11777) xs11841 p11777 cert11841.down

private def s11905 : State := ⟨11905,11899,[11905,11904,11903,11900,11901,11902]⟩
private def xs11905 : List (Nat × Nat) := [(11840,13),(11843,7541),(11844,5),(11845,41),(11846,13),(11847,5),(11848,797),(11849,5),(11850,701),(11851,1049),(11852,5),(11853,29),(11854,5),(11855,229),(11856,17),(11857,5),(11858,113),(11859,5),(11860,17),(11861,53),(11862,5),(11863,101),(11864,5),(11865,89),(11866,521),(11867,5),(11868,149),(11869,5),(11870,29),(11871,2381),(11872,5),(11873,17),(11874,5),(11877,3),(11876,5),(11875,1361),(11878,13),(11879,5),(11880,13),(11881,5581),(11882,5),(11883,1213),(11884,5),(11885,13),(11886,41),(11887,5),(11890,353),(11889,17),(11888,5),(11891,5),(11892,5),(11893,13),(11894,5),(11895,41),(11896,2129),(11897,5),(11898,13),(11899,5),(11902,5),(11901,5),(11900,61),(11903,11353),(11904,5),(11905,733)]
set_option maxRecDepth 40000 in
private def cert11905 : PLift (walkWitness s11841 xs11905 = some s11905) :=
  ⟨by decide +kernel⟩
private theorem p11905 : Prefix 11905 s11905.last (Used s11905) :=
  witnessPrefix (n:=11841) (s:=s11841) xs11905 p11841 cert11905.down

private def s11917 : State := ⟨11925,11911,[11925,11920,11915,11914,11913,11912]⟩
private def xs11917 : List (Nat × Nat) := [(11906,13),(11907,5),(11910,3),(11909,1433),(11908,5),(11911,5),(11912,5),(11913,73),(11914,5),(11915,1753),(11920,5),(11925,5)]
set_option maxRecDepth 40000 in
private def cert11917 : PLift (walkWitness s11905 xs11917 = some s11917) :=
  ⟨by decide +kernel⟩
private theorem p11917 : Prefix 11917 s11917.last (Used s11917) :=
  witnessPrefix (n:=11905) (s:=s11905) xs11917 p11905 cert11917.down

theorem witness : ∃ U, Prefix 11917 11925 U := ⟨_,p11917⟩
end OMA.A203077.Trace

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203077.main) := by
  intro claimed
  obtain ⟨U,hu⟩ := OMA.A203077.Trace.witness
  have upper := (claimed 11917 11925 U hu).1
  omega
