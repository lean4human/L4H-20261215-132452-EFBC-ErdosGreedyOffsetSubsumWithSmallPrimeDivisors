import Target
import Mathlib

private def erdos460GreedyPrefix (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 =>
      let selected := erdos460GreedyPrefix n t
      if t + 1 = 1 ∨ ∀ b ∈ selected, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) selected
      else selected

def erdos460Selected (n : ℕ) : Finset ℕ :=
  (erdos460GreedyPrefix n (n - 1)).filter (fun a => 0 < a ∧ a < n)

def erdos460HasSmallPrimeDivisor (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

noncomputable def erdos460Subsum (n : ℕ) : ℝ := by
  classical
  exact Finset.sum ((erdos460Selected n).filter (erdos460HasSmallPrimeDivisor n)) (fun a => (1 : ℝ) / (a : ℝ))

private def localGreedyDiverges : Prop :=
  Filter.Tendsto erdos460Subsum Filter.atTop Filter.atTop


theorem greedyPrefix_mono_step (n t : ℕ) :
    erdos460GreedyPrefix n t ⊆ erdos460GreedyPrefix n (t+1) := by
  simp only [erdos460GreedyPrefix]
  split
  · exact Finset.subset_insert _ _
  · exact fun _ h => h

theorem greedyPrefix_bounds (n t : ℕ) :
    (0 ∈ erdos460GreedyPrefix n t) ∧
      ∀ a ∈ erdos460GreedyPrefix n t, a ≤ t := by
  induction t with
  | zero => simp [erdos460GreedyPrefix]
  | succ t ih =>
    refine ⟨greedyPrefix_mono_step n t ih.1, ?_⟩
    intro a ha
    simp only [erdos460GreedyPrefix] at ha
    split at ha
    · exact (Finset.mem_insert.mp ha).elim (fun e => e.le) (fun h => (ih.2 a h).trans (Nat.le_succ _))
    · exact (ih.2 a ha).trans (Nat.le_succ _)

theorem greedyPrefix_pairwise (n t : ℕ) (hn : 0 < n) :
    Set.Pairwise (↑(erdos460GreedyPrefix n t) : Set ℕ)
      (fun a b => Nat.Coprime (n-a) (n-b)) := by
  induction t with
  | zero => simp [erdos460GreedyPrefix, Set.Pairwise]
  | succ t ih =>
    intro a ha b hb hab
    simp only [Finset.mem_coe, erdos460GreedyPrefix] at ha hb
    by_cases h : t+1=1 ∨ ∀ b ∈ erdos460GreedyPrefix n t, Nat.Coprime (n-(t+1)) (n-b)
    · rw [ite_eq_left h] at ha hb
      have hnew (u : ℕ) (hu : u ∈ erdos460GreedyPrefix n t) : Nat.Coprime (n-(t+1)) (n-u) := by
        rcases h with ht | hpair
        · have et : t=0 := by omega
          subst t
          have eu : u=0 := by simpa [erdos460GreedyPrefix] using hu
          subst u
          cases n with
          | zero => omega
          | succ p => simpa using (Nat.coprime_succ_self p).symm
        · exact hpair u hu
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact hnew b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hnew a ha).symm
      · exact ih ha hb hab
    · rw [ite_eq_right h] at ha hb
      exact ih ha hb hab


theorem selected_prime_witness_is_unique (n t p : ℕ) (hn : 0<n) (hp : p.Prime)
    {a b : ℕ} (ha : a ∈ erdos460GreedyPrefix n t) (hb : b ∈ erdos460GreedyPrefix n t)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) :
    a = b := by
  by_contra hne
  have hc := greedyPrefix_pairwise n t hn ha hb hne
  have hd := Nat.dvd_gcd hpa hpb
  rw [show Nat.gcd (n-a) (n-b)=1 from hc] at hd
  exact hp.not_dvd_one hd


theorem small_prime_offset_count (n bound : ℕ) (A : Finset ℕ)
    (hsel : A ⊆ erdos460Selected n)
    (hprime : ∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ p ≤ bound ∧ p ∣ n-a) :
    A.card ≤ ((Finset.range (bound+1)).filter Nat.Prime).card := by
  classical
  choose p hp using hprime
  let P (a : ℕ) := if ha : a ∈ A then p a ha else 0
  apply Finset.card_le_card_of_injOn P
  · intro a ha
    have ha' : a ∈ A := ha
    have h := hp a ha'
    simpa [P, ha', Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using
      And.intro h.2.1 h.1
  · intro a ha b hb he
    have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    simp only [P, dite_eq_left ha', dite_eq_left hb'] at he
    have hsa := Finset.mem_filter.mp (hsel ha')
    have hsb := Finset.mem_filter.mp (hsel hb')
    have hd := (hp b hb').2.2
    rw [← he] at hd
    exact selected_prime_witness_is_unique n (n-1) (p a ha')
      (by omega) (hp a ha').1 hsa.1 hsb.1 (hp a ha').2.2 hd

open Finset
open scoped BigOperators

noncomputable def offsetRecip (n : ℕ) : ℝ := (n : ℝ)⁻¹

noncomputable def offsetHarmonic (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, offsetRecip n

def offsetRough (N y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => y < n.minFac ∨ n = 1)

theorem offsetRough.mem_iff (N y n : ℕ) :
    n ∈ offsetRough N y ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ n := by
  simp only [offsetRough, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hn, hN⟩, hrough⟩
    refine ⟨hn, hN, ?_⟩
    intro p hp hpy hpd
    rcases hrough with hlt | rfl
    · exact (not_le_of_gt (hlt.trans_le (Nat.minFac_le_of_dvd hp.two_le hpd))) hpy
    · exact hp.not_dvd_one hpd
  · rintro ⟨hn, hN, hrough⟩
    refine ⟨⟨hn, hN⟩, ?_⟩
    by_cases h : n = 1
    · exact Or.inr h
    · exact Or.inl (lt_of_not_ge (fun hle =>
        hrough _ (Nat.minFac_prime h) hle (Nat.minFac_dvd n)))

theorem offsetRough.coprime (N y t d : ℕ) (ht : t ∈ offsetRough N y)
    (hd : d ∈ Icc 1 y) : t.Coprime d := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd t d ≠ 1 from h)
  have hdd := hpd.trans (Nat.gcd_dvd_right t d)
  exact (offsetRough.mem_iff N y t).mp ht |>.2.2 p hp
    ((Nat.le_of_dvd (by have := (mem_Icc.mp hd).1; omega) hdd).trans (mem_Icc.mp hd).2)
    (hpd.trans (Nat.gcd_dvd_left t d))

theorem offsetRough.harmonic_mul_le (N y : ℕ) :
    (∑ t ∈ offsetRough N y, offsetRecip t) * offsetHarmonic y ≤
      offsetHarmonic (N*y) := by
  rw [offsetHarmonic, sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product (offsetRough N y) (Icc 1 y)
    (fun i : ℕ × ℕ => offsetRecip i.1 * offsetRecip i.2)]
  apply sum_le_sum_of_injOn (fun i : ℕ × ℕ => i.1 * i.2)
  · intro i hi j hj he
    change i.1 * i.2 = j.1 * j.2 at he
    obtain ⟨hit, hid⟩ := mem_product.mp hi
    obtain ⟨hjt, hjd⟩ := mem_product.mp hj
    have hij : i.1 ∣ j.1 := (offsetRough.coprime N y _ _ hit hjd).dvd_of_dvd_mul_right
      (he ▸ dvd_mul_right i.1 i.2)
    have hji : j.1 ∣ i.1 := (offsetRough.coprime N y _ _ hjt hid).dvd_of_dvd_mul_right
      (he.symm ▸ dvd_mul_right j.1 j.2)
    have ht := Nat.dvd_antisymm hij hji
    have hpos : 0 < i.1 := (offsetRough.mem_iff N y _ |>.mp hit).1
    exact Prod.ext ht (Nat.eq_of_mul_eq_mul_left hpos (by simpa only [← ht] using he))
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    obtain ⟨hit, hid⟩ := mem_product.mp hi
    obtain ⟨ht, hN, _⟩ := (offsetRough.mem_iff N y _).mp hit
    obtain ⟨hd, hy⟩ := mem_Icc.mp hid
    exact mem_Icc.mpr ⟨Nat.mul_le_mul ht hd, Nat.mul_le_mul hN hy⟩
  · intro i _
    simp [offsetRecip, Nat.cast_mul, mul_comm]
  · intro m _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg m)

theorem offsetHarmonic.eq_harmonic (N : ℕ) : offsetHarmonic N = (harmonic N : ℝ) := by
  simp [offsetHarmonic, offsetRecip, harmonic_eq_sum_Icc]

theorem offsetHarmonic.log_lower (N : ℕ) : Real.log (N+1) ≤ offsetHarmonic N := by
  rw [offsetHarmonic.eq_harmonic]
  simpa using log_add_one_le_harmonic N

theorem offsetHarmonic.log_upper (N : ℕ) :
    offsetHarmonic N ≤ 1 + Real.log N := by
  rw [offsetHarmonic.eq_harmonic]
  exact harmonic_le_one_add_log N

theorem offsetHarmonic.one_le {N : ℕ} (hN : 1 ≤ N) : 1 ≤ offsetHarmonic N := by
  simpa [offsetRecip, offsetHarmonic] using
    (single_le_sum (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
      (mem_Icc.mpr ⟨le_rfl, hN⟩) :
      offsetRecip 1 ≤ offsetHarmonic N)

theorem offsetHarmonic.mul_le {N y : ℕ} (hy : 1 ≤ y) (hyn : y ≤ N) :
    offsetHarmonic (N*y) ≤ 3 * offsetHarmonic N := by
  have hN := hy.trans hyn
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hyp : 0 < (y : ℝ) := by exact_mod_cast hy
  have hlogN : Real.log N ≤ offsetHarmonic N :=
    (Real.log_le_log hNp (by norm_num)).trans (offsetHarmonic.log_lower N)
  have hlogy : Real.log y ≤ Real.log N := Real.log_le_log hyp (by exact_mod_cast hyn)
  have hupper := offsetHarmonic.log_upper (N*y)
  rw [Nat.cast_mul, Real.log_mul hNp.ne' hyp.ne'] at hupper
  linarith [offsetHarmonic.one_le hN]


theorem offsetRecip.nonneg (n : ℕ) : 0 ≤ offsetRecip n :=
  inv_nonneg.mpr (Nat.cast_nonneg n)

theorem offsetRecip.antitone_pos {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    offsetRecip n ≤ offsetRecip m :=
  inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast hmn)

theorem rough_multiples_weight (N y a p : ℕ) (_hp : 0 < p) :
    (∑ n ∈ (Icc 1 N).filter (fun n => a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y),
      offsetRecip n) ≤
      offsetRecip p * ∑ t ∈ offsetRough N y, offsetRecip t := by
  rw [mul_sum]
  let Q (n : ℕ) := (n-a)/p
  have hmem {n : ℕ}
      (hn : n ∈ (Icc 1 N).filter (fun n => a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y)) :
      p * Q n = n-a ∧ Q n ∈ offsetRough N y := by
    obtain ⟨hn, hna, hdiv, hrough⟩ := mem_filter.mp hn
    have hq : p * Q n = n-a := Nat.mul_div_cancel' hdiv
    obtain ⟨hpos, hN, hR⟩ := (offsetRough.mem_iff N y _).mp hrough
    refine ⟨hq, (offsetRough.mem_iff N y _).mpr ⟨?_, ?_, ?_⟩⟩
    · by_contra! h
      have : Q n = 0 := by omega
      simp [this] at hq
      omega
    · exact (Nat.div_le_self _ _).trans hN
    · intro q hq' hqy hd
      exact hR q hq' hqy (hq ▸ (dvd_mul_of_dvd_right hd p))
  apply sum_le_sum_of_injOn Q
  · intro n hn m hm he
    have hna := (mem_filter.mp hn).2.1
    have hma := (mem_filter.mp hm).2.1
    have h := (hmem hn).1.symm.trans (((congrArg (p * ·) he)).trans (hmem hm).1)
    omega
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    exact (hmem hn).2
  · intro n hn
    rw [← show offsetRecip (p * Q n) = offsetRecip p * offsetRecip (Q n) by
      simp [offsetRecip, Nat.cast_mul, mul_comm],
      (hmem hn).1]
    exact offsetRecip.antitone_pos (by have := (mem_filter.mp hn).2.1; omega) (Nat.sub_le _ _)
  · intro t _ _
    exact mul_nonneg (offsetRecip.nonneg p) (offsetRecip.nonneg t)

open Finset Filter
open scoped BigOperators

theorem bounded_log_mean_refutes_tendsto (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (C : ℝ)
    (hC : ∀ N, ∑ n ∈ Icc 1 N, offsetRecip n * f n ≤ C * offsetHarmonic N) :
    ¬ Tendsto f atTop atTop := by
  intro h
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_atTop.1 h) (max C 0 + 1))
  have hH : Tendsto offsetHarmonic atTop atTop := by
    apply tendsto_atTop_mono offsetHarmonic.log_lower
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := (eventually_atTop.mp ((tendsto_atTop.1 hH)
    ((max C 0 + 1) * offsetHarmonic K + 1)))
  let J := max (K+1) N
  have hJ : K ≤ J := by dsimp [J]; omega
  have hJ' : N ≤ J := le_max_right _ _
  have hsplit : offsetHarmonic J =
      offsetHarmonic K + ∑ n ∈ Ico (K+1) (J+1), offsetRecip n := by
    simp only [offsetHarmonic, ← Ico_add_one_right_eq_Icc]
    exact (sum_Ico_consecutive _ (by omega) (by omega)).symm
  have hsub : Ico (K+1) (J+1) ⊆ Icc 1 J := by
    intro n hn
    simp only [mem_Ico, mem_Icc] at *
    omega
  have hbound := calc
    (max C 0 + 1) * (offsetHarmonic J - offsetHarmonic K)
        = ∑ n ∈ Ico (K+1) (J+1), offsetRecip n * (max C 0 + 1) := by
          rw [hsplit, add_sub_cancel_left, mul_comm, sum_mul]
    _ ≤ ∑ n ∈ Ico (K+1) (J+1), offsetRecip n * f n := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hK n (by have := (mem_Ico.mp hn).1; omega))
        (offsetRecip.nonneg n)
    _ ≤ ∑ n ∈ Icc 1 J, offsetRecip n * f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
        mul_nonneg (offsetRecip.nonneg n) (hf n))
    _ ≤ C * offsetHarmonic J := hC J
  have hnonneg : 0 ≤ offsetHarmonic J := sum_nonneg fun n _ => offsetRecip.nonneg n
  have hbig := hN J hJ'
  have hle := mul_le_mul_of_nonneg_right (le_max_left C (0 : ℝ)) hnonneg
  nlinarith

def offsetPrimes (A B : ℕ) : Finset ℕ := (Ico A B).filter Nat.Prime

theorem offsetPrimes.dyadic_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ,
      (∑ p ∈ offsetPrimes (2^i) (2^(i+1)), offsetRecip p) ≤ C / (i+1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have ht : Tendsto (fun i : ℕ => (2:ℝ)^(i+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_atTop.1 ht) T)
  let D : ℝ := 2 * (Real.log 4 + 1) / Real.log 2
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨D + K + 1, by positivity, fun i => ?_⟩
  let P := offsetPrimes (2^i) (2^(i+1))
  have hden : 0 < (i:ℝ) + 1 := by positivity
  by_cases hi : K ≤ i
  · have hpc : P.card ≤ (2^(i+1) : ℕ).primeCounting := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      apply card_le_card
      intro p hp
      obtain ⟨hp', hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ico.mp hp').2.trans (Nat.lt_succ_self _)), hp⟩
    have hb := hT _ (hK i hi)
    have hfloor : ⌊(2:ℝ)^(i+1)⌋₊ = (2:ℕ)^(i+1) := by
      exact_mod_cast (Nat.floor_natCast ((2:ℕ)^(i+1)))
    rw [hfloor, Real.log_pow, Nat.cast_add, Nat.cast_one] at hb
    have hA : 0 < (2:ℝ)^i := by positivity
    calc
      _ ≤ (P.card : ℝ) * ((2:ℝ)^i)⁻¹ := by
        simpa [nsmul_eq_mul] using
          (sum_le_sum (s := P) (g := fun _ => ((2:ℝ)^i)⁻¹) (by
            intro p hp
            have hle := (mem_Ico.mp (mem_filter.mp hp).1).1
            exact inv_anti₀ hA (by exact_mod_cast hle)))
      _ ≤ D / ((i:ℝ)+1) := by
        apply (le_div_iff₀ hden).2
        have h := (show (P.card : ℝ) ≤ ((2^(i+1) : ℕ).primeCounting : ℝ) by exact_mod_cast hpc).trans hb
        have hden' : 0 < ((i:ℝ)+1) * Real.log 2 := mul_pos hden hlog
        have hh := (le_div_iff₀ hden').1 h
        rw [pow_succ] at hh
        dsimp [D]
        rw [le_div_iff₀ hlog]
        calc
          (P.card : ℝ) * ((2:ℝ)^i)⁻¹ * (↑i+1) * Real.log 2
              = ((P.card : ℝ) * ((↑i+1)*Real.log 2)) / (2:ℝ)^i := by ring
          _ ≤ _ := (div_le_iff₀ hA).2 (by nlinarith only [hh])
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hden.le
  · have hA : 0 < (2^i : ℕ) := by positivity
    have hsum : ∑ p ∈ P, offsetRecip p ≤ 1 := by
      calc
        _ ≤ ∑ p ∈ Ico (2^i) (2^(i+1)), offsetRecip p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => offsetRecip.nonneg n)
        _ ≤ ∑ _ ∈ Ico (2^i) (2^(i+1)), offsetRecip (2^i) :=
          sum_le_sum fun p hp => offsetRecip.antitone_pos hA (mem_Ico.mp hp).1
        _ = 1 := by
          rw [sum_const, Nat.card_Ico, pow_succ, show 2^i * 2 - 2^i = 2^i by omega,
            nsmul_eq_mul]
          exact mul_inv_cancel₀ (by exact_mod_cast hA.ne')
    refine hsum.trans ((le_div_iff₀ hden).mpr ?_)
    have hki : (i : ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
    linarith

open Finset
open scoped BigOperators

noncomputable def properIn (n : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (B ∩ erdos460Selected n).filter (erdos460HasSmallPrimeDivisor n)

theorem properIn.mem_iff {n a : ℕ} {B : Finset ℕ} :
    a ∈ properIn n B ↔ a ∈ B ∧ a ∈ erdos460Selected n ∧ erdos460HasSmallPrimeDivisor n a := by
  classical
  simp [properIn, and_assoc]

noncomputable def properBlock (n A U : ℕ) : ℝ :=
  ∑ a ∈ properIn n (Ico A U), offsetRecip a

theorem properBlock.pointwise (n N A U y : ℕ) (hN : n ≤ N) (hA : 0 < A) :
    properBlock n A U ≤
      (y:ℝ) * offsetRecip A +
      ∑ a ∈ Ico A U, offsetRecip a *
        ∑ p ∈ offsetPrimes (y+1) U,
          if a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y then 1 else 0 := by
  classical
  let Good := properIn n (Ico A U)
  let Small (a : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∣ n-a
  let Upper (a : ℕ) := ∑ p ∈ offsetPrimes (y+1) U,
    (if a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y then 1 else 0 : ℝ)
  have hU (a : ℕ) : 0 ≤ Upper a := sum_nonneg fun p _ => by split <;> norm_num
  change (∑ a ∈ Good, offsetRecip a) ≤ (y:ℝ) * offsetRecip A +
    ∑ a ∈ Ico A U, offsetRecip a * Upper a
  rw [← sum_filter_add_sum_filter_not Good Small]
  apply add_le_add
  · have hc := small_prime_offset_count n y (Good.filter Small)
      (fun a ha => (properIn.mem_iff.mp (mem_filter.mp ha).1).2.1)
      (fun a ha => (mem_filter.mp ha).2)
    have hy : ((range (y+1)).filter Nat.Prime).card ≤ y := by
      calc
        _ ≤ (Ico 1 (y+1)).card := card_le_card (by
          intro p hp
          exact mem_Ico.mpr ⟨(mem_filter.mp hp).2.one_lt.le, mem_range.mp (mem_filter.mp hp).1⟩)
        _ = y := by simp
    calc
      _ ≤ ∑ _ ∈ Good.filter Small, offsetRecip A := by
        apply sum_le_sum
        intro a ha
        exact offsetRecip.antitone_pos hA
          (mem_Ico.mp (properIn.mem_iff.mp (mem_filter.mp ha).1).1).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.trans hy) (offsetRecip.nonneg A)
  · apply sum_le_sum_of_injOn id
    · exact fun _ _ _ _ h => h
    · simpa using (show Good.filter (fun a => ¬Small a) ⊆ Ico A U from
        fun a ha => (properIn.mem_iff.mp (mem_filter.mp ha).1).1)
    · intro a ha
      obtain ⟨hm, hnsmall⟩ := mem_filter.mp ha
      obtain ⟨hAu, hsel, p, hp, hpa, hpd⟩ := properIn.mem_iff.mp hm
      have han := (mem_filter.mp hsel).2.2
      have hpy : y < p := by
        by_contra! h
        exact hnsmall ⟨p, hp, h, hpd⟩
      have hp' : p ∈ offsetPrimes (y+1) U :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hpa.trans_lt (mem_Ico.mp hAu).2⟩, hp⟩
      have hR : n-a ∈ offsetRough N y := (offsetRough.mem_iff N y _).2
        ⟨by omega, by omega, fun q hq hqy hqd => hnsmall ⟨q, hq, hqy, hqd⟩⟩
      have hUpper : 1 ≤ Upper a := by
        have hs := single_le_sum (f := fun p =>
          if a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y then (1:ℝ) else 0)
          (fun x _ => by split <;> norm_num) hp'
        simpa [han, hpd, hR, Upper] using hs
      simpa using mul_le_mul_of_nonneg_left hUpper (offsetRecip.nonneg a)
    · intro a _ _
      exact mul_nonneg (offsetRecip.nonneg a) (hU a)

theorem properBlock.log_sum (N A U y : ℕ) (hA : 0 < A) :
    (∑ n ∈ Icc 1 N, offsetRecip n * properBlock n A U) ≤
      (y:ℝ) * offsetRecip A * offsetHarmonic N +
      (∑ a ∈ Ico A U, offsetRecip a) *
        (∑ p ∈ offsetPrimes (y+1) U, offsetRecip p) *
        (∑ t ∈ offsetRough N y, offsetRecip t) := by
  classical
  let good (a p n : ℕ) := a < n ∧ p ∣ n-a ∧ n-a ∈ offsetRough N y
  let P := offsetPrimes (y+1) U
  calc
    _ ≤ ∑ n ∈ Icc 1 N, offsetRecip n *
        ((y:ℝ) * offsetRecip A +
          ∑ a ∈ Ico A U, offsetRecip a * ∑ p ∈ P, (if good a p n then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left
        (properBlock.pointwise n N A U y (mem_Icc.mp hn).2 hA) (offsetRecip.nonneg n)
    _ = (y:ℝ) * offsetRecip A * offsetHarmonic N +
        ∑ a ∈ Ico A U, offsetRecip a *
          ∑ p ∈ P, ∑ n ∈ (Icc 1 N).filter (good a p), offsetRecip n := by
      simp only [mul_add, sum_add_distrib, offsetHarmonic]
      congr 1
      · rw [mul_sum]
        apply sum_congr rfl
        intro n _
        ring
      · simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        change offsetRecip n * (offsetRecip a * (if good a p n then 1 else 0)) =
          (if good a p n then offsetRecip a * offsetRecip n else 0)
        by_cases h : good a p n <;> simp [h, mul_comm]
    _ ≤ _ := by
      gcongr _ + ?_
      calc
        _ ≤ ∑ a ∈ Ico A U, offsetRecip a *
            ∑ p ∈ P, offsetRecip p * ∑ t ∈ offsetRough N y, offsetRecip t := by
          apply sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (offsetRecip.nonneg a)
          apply sum_le_sum
          intro p hp
          exact rough_multiples_weight N y a p (mem_filter.mp hp).2.pos
        _ = _ := by simp_rw [← sum_mul, mul_assoc]; rfl

open Finset Filter
open scoped BigOperators

theorem sum_power_windows (f : ℕ → ℝ) (r s : ℕ) (hrs : r ≤ s) :
    ∑ p ∈ Ico ((2:ℕ)^r) (2^s), f p =
      ∑ i ∈ Ico r s, ∑ p ∈ Ico ((2:ℕ)^i) (2^(i+1)), f p := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ s hrs ih =>
    have hpow : (2:ℕ)^r ≤ 2^s := Nat.pow_le_pow_right (by decide) hrs
    have hnext : (2:ℕ)^s ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_Ico_consecutive f hpow hnext, ih, sum_Ico_succ_top hrs]

theorem offsetRecip.power_window_le (r s : ℕ) (hrs : r ≤ s) :
    ∑ a ∈ Ico ((2:ℕ)^r) (2^s), offsetRecip a ≤ (s-r : ℕ) := by
  rw [sum_power_windows _ _ _ hrs]
  calc
    _ ≤ ∑ i ∈ Ico r s, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      have hA : 0 < (2^i : ℕ) := by positivity
      calc
        _ ≤ ∑ _ ∈ Ico (2^i) (2^(i+1)), offsetRecip (2^i) :=
          sum_le_sum fun p hp => offsetRecip.antitone_pos hA (mem_Ico.mp hp).1
        _ = 1 := by
          rw [sum_const, Nat.card_Ico, pow_succ, show 2^i * 2 - 2^i = 2^i by omega,
            nsmul_eq_mul]
          exact mul_inv_cancel₀ (by exact_mod_cast hA.ne')
    _ = _ := by simp

theorem offsetPrimes.power_window_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℕ, ∑ p ∈ offsetPrimes (2^i) (2^(i+1)), offsetRecip p ≤ C / (i+1))
    (r s : ℕ) (hrs : r ≤ s) :
    ∑ p ∈ offsetPrimes (2^r+1) (2^s), offsetRecip p ≤
      (s-r : ℕ) * (C / ((r:ℝ)+1)) := by
  classical
  calc
    _ ≤ ∑ p ∈ offsetPrimes (2^r) (2^s), offsetRecip p := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => offsetRecip.nonneg p)
      intro p hp
      obtain ⟨hp, hprime⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by have := (mem_Ico.mp hp).1; omega,
        (mem_Ico.mp hp).2⟩, hprime⟩
    _ = ∑ i ∈ Ico r s, ∑ p ∈ offsetPrimes (2^i) (2^(i+1)), offsetRecip p := by
      simp only [offsetPrimes, sum_filter]
      exact sum_power_windows _ _ _ hrs
    _ ≤ ∑ _ ∈ Ico r s, C / ((r:ℝ)+1) := by
      apply sum_le_sum
      intro i hi
      have hri : (r:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      exact (h i).trans (div_le_div_of_nonneg_left hC (by positivity) (by linarith))
    _ = _ := by simp [nsmul_eq_mul]

theorem offsetHarmonic.pow2_lower (r : ℕ) : ((r:ℝ)+1) * (Real.log 2/2) ≤
    offsetHarmonic (2^r) := by
  have hp : 0 < (2:ℝ)^r := by positivity
  have h := (Real.log_le_log hp (by norm_num : (2:ℝ)^r ≤ (2:ℝ)^r + 1)).trans
    (show Real.log ((2:ℝ)^r + 1) ≤ offsetHarmonic (2^r) from by
      simpa using offsetHarmonic.log_lower (2^r))
  rw [Real.log_pow] at h
  have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := offsetHarmonic.one_le (N := 2^r)
    (Nat.one_le_iff_ne_zero.mpr (by positivity))
  linarith

open Finset Filter
open scoped BigOperators

def properBlockStart (j : ℕ) : ℕ := 2^((j+1)^2)

def properBlockCutoff (j : ℕ) : ℕ := 2^(j^2)

noncomputable def properBlockBound (C : ℝ) (j : ℕ) : ℝ :=
  (1/2:ℝ)^j + (288*C / Real.log 2) / ((j:ℝ)+1)^2

theorem properBlock.normalized_bound {C : ℝ} (hC : 0 ≤ C)
    (hprime : ∀ i : ℕ, ∑ p ∈ offsetPrimes (2^i) (2^(i+1)), offsetRecip p ≤ C / (i+1))
    (N j : ℕ) :
    (∑ n ∈ Icc 1 N, offsetRecip n *
      properBlock n (properBlockStart j) (properBlockStart (j+1))) ≤
      properBlockBound C j * offsetHarmonic N := by
  let A := properBlockStart j
  let U := properBlockStart (j+1)
  let y := properBlockCutoff j
  have hA : 0 < A := by dsimp [A, properBlockStart]; positivity
  have hH : 0 ≤ offsetHarmonic N := sum_nonneg fun n _ => offsetRecip.nonneg n
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ properBlockBound C j := by unfold properBlockBound; positivity
  by_cases hAN : A ≤ N
  · have hyA : y ≤ A := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le j])
    have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr (by dsimp [y, properBlockCutoff]; positivity)
    have hs := properBlock.log_sum N A U y hA
    let R := ∑ t ∈ offsetRough N y, offsetRecip t
    have hR0 : 0 ≤ R := sum_nonneg fun n _ => offsetRecip.nonneg n
    have hr := (offsetRough.harmonic_mul_le N y).trans (offsetHarmonic.mul_le hy (hyA.trans hAN))
    let x : ℝ := (j:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    have hr' : R ≤ (12 / Real.log 2) * offsetHarmonic N / x^2 := by
      have hr0 : x^2 * (Real.log 2/4) ≤ offsetHarmonic y := by
        have hb := offsetHarmonic.pow2_lower (j^2)
        push_cast at hb
        have hb' : x^2 ≤ 2*((j:ℝ)^2+1) := by
          dsimp [x]
          nlinarith [sq_nonneg ((j:ℝ)-1)]
        exact (by
          calc
            _ ≤ (2*((j:ℝ)^2+1)) * (Real.log 2/4) :=
              mul_le_mul_of_nonneg_right hb' (by positivity)
            _ = _ := by ring
            _ ≤ offsetHarmonic y := hb)
      have hm := (mul_le_mul_of_nonneg_left hr0 hR0).trans hr
      have hs' := mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 / Real.log 2 by positivity)
      apply (le_div_iff₀ (sq_pos_of_pos hx)).2
      have hl : Real.log 2 ≠ 0 := hlog.ne'
      convert hs' using 1 <;> field_simp <;> ring
    have ha : ∑ a ∈ Ico A U, offsetRecip a ≤ 3*x := by
      have hb := offsetRecip.power_window_le ((j+1)^2) ((j+1+1)^2) (by nlinarith [Nat.zero_le j])
      refine hb.trans ?_
      dsimp [x]
      rw [Nat.cast_sub (by nlinarith [Nat.zero_le j])]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hp : ∑ p ∈ offsetPrimes (y+1) U, offsetRecip p ≤ 8*C/x := by
      have hb := offsetPrimes.power_window_le hC hprime (j^2) ((j+1+1)^2)
        (by nlinarith [Nat.zero_le j])
      refine hb.trans ?_
      rw [Nat.cast_sub (by nlinarith [Nat.zero_le j])]
      push_cast
      have hJ : 0 < (j:ℝ)^2+1 := by positivity
      have hd : x^2 ≤ 2*((j:ℝ)^2+1) := by
        dsimp [x]
        nlinarith [sq_nonneg ((j:ℝ)-1)]
      calc
        _ = 4*x*(C / ((j:ℝ)^2+1)) := by dsimp [x]; ring
        _ ≤ _ := by
          apply (le_div_iff₀ hx).2
          rw [show 4*x*(C / ((j:ℝ)^2+1))*x = (4*C*x^2)/((j:ℝ)^2+1) by ring]
          apply (div_le_iff₀ hJ).2
          nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*C by positivity)]
    have hyq : (y:ℝ) * offsetRecip A ≤ (1/2:ℝ)^j := by
      have he : (j+1)^2 = j^2 + (2*j+1) := by ring
      dsimp [A, y, properBlockStart, properBlockCutoff, offsetRecip]
      push_cast
      rw [he, pow_add, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
      rw [← inv_pow]
      have hmul : j ≤ 2*j+1 := by omega
      simpa [one_div] using (pow_le_pow_of_le_one
        (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (show (2:ℝ)⁻¹ ≤ 1 by norm_num) hmul)
    have hsa : 0 ≤ ∑ a ∈ Ico A U, offsetRecip a :=
      sum_nonneg fun a _ => offsetRecip.nonneg a
    have hsp : 0 ≤ ∑ p ∈ offsetPrimes (y+1) U, offsetRecip p :=
      sum_nonneg fun p _ => offsetRecip.nonneg p
    have hpos : 0 ≤ 3*x := by positivity
    have hpos' : 0 ≤ 8*C/x := by positivity
    refine hs.trans ?_
    calc
      _ ≤ (1/2:ℝ)^j * offsetHarmonic N +
          (3*x) * (8*C/x) * ((12 / Real.log 2) * offsetHarmonic N / x^2) := by
        apply add_le_add (mul_le_mul_of_nonneg_right hyq hH)
        refine mul_le_mul ?_ hr' hR0 (mul_nonneg hpos hpos')
        exact mul_le_mul ha hp hsp hpos
      _ = _ := by
        unfold properBlockBound
        change _ = ((1/2:ℝ)^j + (288*C/Real.log 2)/x^2) * offsetHarmonic N
        field_simp
        ring
  · apply le_trans _ (mul_nonneg hB hH)
    apply sum_nonpos
    intro n hn
    have hzero : properIn n (Ico A U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hl, hs, _⟩ := properIn.mem_iff.mp ha
      have hal := (mem_Ico.mp hl).1
      have han := (mem_filter.mp hs).2.2
      have hnN := (mem_Icc.mp hn).2
      omega
    change offsetRecip n * (∑ a ∈ properIn n (Ico A U), offsetRecip a) ≤ 0
    simp [hzero]


theorem properBlockBound.summable (C : ℝ) : Summable (properBlockBound C) := by
  have hp : Summable (fun j : ℕ => (1:ℝ) / (j:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hps := (summable_nat_add_iff 1).2 hp
  have hps' : Summable (fun j : ℕ => (288*C / Real.log 2) / ((j:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      (hps.mul_left (288*C / Real.log 2))
  exact summable_geometric_two.add hps'

theorem properBlockStart.monotone : Monotone properBlockStart := by
  intro x y h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem properBlock.adjacent (n A B C : ℕ) (hab : A ≤ B) (hbc : B ≤ C) :
    properBlock n A B + properBlock n B C = properBlock n A C := by
  classical
  let f (a : ℕ) := if a ∈ erdos460Selected n ∧ erdos460HasSmallPrimeDivisor n a
    then offsetRecip a else 0
  have he (X Y : ℕ) : properBlock n X Y = ∑ a ∈ Ico X Y, f a := by
    unfold properBlock
    have hfilter : properIn n (Ico X Y) =
        (Ico X Y).filter (fun a => a ∈ erdos460Selected n ∧ erdos460HasSmallPrimeDivisor n a) := by
      ext a
      simp only [properIn.mem_iff, mem_filter]
    rw [hfilter, sum_filter]
  simp only [he]
  exact sum_Ico_consecutive f hab hbc

theorem properBlock.partition (n J : ℕ) :
    properBlock n 2 (properBlockStart J) =
      ∑ j ∈ range J, properBlock n (properBlockStart j) (properBlockStart (j+1)) := by
  induction J with
  | zero => simp [properBlock, properIn, properBlockStart]
  | succ J ih =>
    rw [sum_range_succ, ← ih]
    symm
    apply properBlock.adjacent
    · have h := properBlockStart.monotone (Nat.zero_le J)
      norm_num [properBlockStart] at h ⊢
      exact h
    · exact properBlockStart.monotone (Nat.le_succ J)

theorem erdos460Subsum_eq_blocks (n N : ℕ) (hn : n ≤ N) :
    erdos460Subsum n =
      ∑ j ∈ range (N+1), properBlock n (properBlockStart j) (properBlockStart (j+1)) := by
  classical
  rw [← properBlock.partition]
  unfold erdos460Subsum properBlock
  have hUpper : N < properBlockStart (N+1) := by
    have hh : N < (2:ℕ)^N := Nat.lt_pow_self (by decide)
    refine hh.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    nlinarith [Nat.zero_le N]
  have he : (erdos460Selected n).filter (erdos460HasSmallPrimeDivisor n) =
      properIn n (Ico 2 (properBlockStart (N+1))) := by
    ext a
    rw [properIn.mem_iff, mem_filter]
    constructor
    · rintro ⟨hs, hp⟩
      obtain ⟨p, hprime, hpa, hpd⟩ := hp
      have ha := (mem_filter.mp hs).2.2
      exact ⟨mem_Ico.mpr ⟨hprime.two_le.trans hpa, ha.trans (hn.trans_lt hUpper)⟩,
        hs, p, hprime, hpa, hpd⟩
    · exact fun h => h.2
  rw [he]
  simp [offsetRecip, one_div]

theorem efbc_disproof : ¬ localGreedyDiverges := by
  classical
  obtain ⟨C, hC, hprime⟩ := offsetPrimes.dyadic_bound
  let D := ∑' j : ℕ, properBlockBound C j
  have hnonneg (n : ℕ) : 0 ≤ erdos460Subsum n := by
    unfold erdos460Subsum
    exact sum_nonneg fun a _ => by positivity
  change ¬ Tendsto erdos460Subsum atTop atTop
  refine bounded_log_mean_refutes_tendsto erdos460Subsum hnonneg D ?_
  intro N
  show ∑ n ∈ Icc 1 N, offsetRecip n * erdos460Subsum n ≤ D * offsetHarmonic N
  ·
    calc
      _ = ∑ j ∈ range (N+1), ∑ n ∈ Icc 1 N, offsetRecip n *
          properBlock n (properBlockStart j) (properBlockStart (j+1)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n hn
        rw [erdos460Subsum_eq_blocks n N (mem_Icc.mp hn).2, mul_sum]
      _ ≤ ∑ j ∈ range (N+1), properBlockBound C j * offsetHarmonic N :=
        sum_le_sum fun j _ => properBlock.normalized_bound hC hprime N j
      _ ≤ D * offsetHarmonic N := by
        rw [← sum_mul]
        have he := (properBlockBound.summable C).sum_le_tsum (range (N+1))
          (fun j _ => show 0 ≤ properBlockBound C j by
            have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
            unfold properBlockBound
            positivity)
        exact mul_le_mul_of_nonneg_right he (sum_nonneg fun n _ => offsetRecip.nonneg n)

private theorem exactGreedyTarget : localGreedyDiverges ↔ wishpool_target_prop := by
  unfold localGreedyDiverges wishpool_target_prop
  apply Eq.to_iff
  congr 1
  funext n
  conv => lhs; whnf
  conv => rhs; whnf
  congr 2
  apply congrArg Finset.val
  congr 1
  conv => lhs; whnf
  conv => rhs; whnf
  apply Finset.val_injective
  congr 3
  apply congrArg Finset.val
  generalize n - 1 = t
  induction t with
  | zero => rfl
  | succ t ih =>
    conv => lhs; whnf
    conv => rhs; whnf
    rw [ih]

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => efbc_disproof (exactGreedyTarget.mpr h)
