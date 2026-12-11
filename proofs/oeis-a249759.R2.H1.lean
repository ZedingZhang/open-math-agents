import OMAReductions.R_oeis_a249759_R2

-- Credit: @ZedingZhang

/-! Proper divisors of Fermat numbers from the FermatSearch factor list.
Each modular squaring and every proper-divisor comparison is checked by the kernel.
Source: https://www.fermatsearch.org/factors/faclist.php
-/
namespace FermatFactorCertificates

def residue (d : ℕ) : ℕ → ℕ
  | 0 => 2%d
  | n+1 => (residue d n)^2 % d

theorem residue_eq (d n : ℕ) : residue d n = (2^(2^n))%d := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    rw [residue, ih, pow_succ (2:ℕ) n, pow_mul, pow_two, pow_two]
    exact (Nat.mul_mod _ _ d).symm

def valid (entry : ℕ × ℕ) : Bool := decide
  (1 < entry.2 ∧ entry.2 < Nat.fermatNumber (min entry.1 10) ∧
    (residue entry.2 entry.1+1)%entry.2=0)

theorem composite {n d : ℕ} (cert : valid (n,d) = true) : ¬ (Nat.fermatNumber n).Prime := by
  obtain ⟨large,proper,rem⟩ := of_decide_eq_true cert
  apply Nat.not_prime_of_dvd_of_lt (m:=d) _ large
    (proper.trans_le (Nat.fermatNumber_mono (min_le_left n 10)))
  apply Nat.dvd_of_mod_eq_zero
  change (residue d n+1)%d=0 at rem
  rw [Nat.fermatNumber,Nat.add_mod,← residue_eq,Nat.mod_eq_of_lt large]
  exact rem

def table : List (ℕ × ℕ) :=
  [ (5, 641),
    (6, 274177),
    (7, 59649589127497217),
    (8, 1238926361552897),
    (9, 2424833),
    (10, 45592577),
    (11, 319489),
    (12, 114689),
    (13, 2710954639361),
    (14, 116928085873074369829035993834596371340386703423373313),
    (15, 1214251009),
    (16, 825753601),
    (17, 31065037602817),
    (18, 13631489),
    (19, 70525124609),
    (21, 4485296422913),
    (22, 64658705994591851009055774868504577),
    (23, 167772161),
    (25, 25991531462657),
    (26, 76861124116481),
    (27, 151413703311361),
    (28, 1766730974551267606529),
    (29, 2405286912458753),
    (30, 640126220763137),
    (31, 46931635677864055013377),
    (32, 25409026523137) ]

set_option maxRecDepth 10000 in
theorem all_valid : table.all valid = true := by decide +kernel

theorem listed {n : ℕ} (mem : n ∈ table.map Prod.fst) : ¬ (Nat.fermatNumber n).Prime := by
  obtain ⟨⟨m,d⟩,hm,eq⟩ := List.mem_map.mp mem
  change m=n at eq
  subst m
  exact composite (List.all_eq_true.mp all_valid _ hm)

set_option maxRecDepth 10000 in
private theorem cover : ∀ b : Fin 33, 5 ≤ b.val → b.val ≠ 20 → b.val ≠ 24 →
    b.val ∈ table.map Prod.fst := by decide +kernel

theorem small_exclusions {b : ℕ} (lo : 5 ≤ b) (hi : b ≤ 32) (h20 : b ≠ 20) (h24 : b ≠ 24) :
    ¬ (Nat.fermatNumber b).Prime := listed (cover ⟨b,by omega⟩ lo h20 h24)

end FermatFactorCertificates

theorem OMA.solution : OMA.R_oeis_a249759_R2.H1 :=
  fun _ lo hi h20 h24 => FermatFactorCertificates.small_exclusions lo hi h20 h24
