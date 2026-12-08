import Target

open scoped BigOperators

private def innerDivisors (k : ℕ) : Finset ℕ :=
  ((Finset.range k).image (fun i => 2 * 6 ^ i)) ∪
  ((Finset.range k).image (fun i => 3 * 6 ^ i))

private theorem layerBounds (i a : ℕ) (ha : 1 < a) (ha' : a < 6) :
    6 ^ i < a * 6 ^ i ∧ a * 6 ^ i < 6 ^ (i + 1) := by
  have hpos : 0 < (6 : ℕ) ^ i := by positivity
  constructor
  · simpa using Nat.mul_lt_mul_of_pos_right ha hpos
  · rw [pow_succ, mul_comm (6 ^ i) 6]
    exact Nat.mul_lt_mul_of_pos_right ha' hpos

private theorem sameLayer {a b i j : ℕ}
    (ha : 1 < a) (ha' : a < 6) (hb : 1 < b) (hb' : b < 6)
    (h : a * 6 ^ i = b * 6 ^ j) : i = j := by
  have hi := layerBounds i a ha ha'
  have hj := layerBounds j b hb hb'
  have hmono := (pow_right_strictMono₀ (by decide : 1 < (6 : ℕ))).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : (6 : ℕ) ^ (i + 1) ≤ 6 ^ j := hmono (Nat.succ_le_of_lt hij)
    exact (lt_trans (lt_of_lt_of_le hi.2 hle) hj.1).ne h
  · have hle : (6 : ℕ) ^ (j + 1) ≤ 6 ^ i := hmono (Nat.succ_le_of_lt hji)
    exact (lt_trans (lt_of_lt_of_le hj.2 hle) hi.1).ne h.symm

private theorem sumInner (k : ℕ) :
    (∑ d ∈ innerDivisors k, d) + 1 = 6 ^ k := by
  have hdisj : Disjoint ((Finset.range k).image (fun i => 2 * 6 ^ i))
      ((Finset.range k).image (fun i => 3 * 6 ^ i)) := by
    rw [Finset.disjoint_left]
    intro d h₂ h₃
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h₃
    have hij := sameLayer (by decide) (by decide) (by decide) (by decide) hj
    subst j
    have hpos : 0 < (6 : ℕ) ^ i := by positivity
    omega
  have hinj₂ : Function.Injective (fun i : ℕ => 2 * (6 : ℕ) ^ i) := by
    intro i j h
    exact sameLayer (by decide) (by decide) (by decide) (by decide) h
  have hinj₃ : Function.Injective (fun i : ℕ => 3 * (6 : ℕ) ^ i) := by
    intro i j h
    exact sameLayer (by decide) (by decide) (by decide) (by decide) h
  unfold innerDivisors
  rw [Finset.sum_union hdisj, Finset.sum_image hinj₂.injOn, Finset.sum_image hinj₃.injOn]
  clear hdisj hinj₂ hinj₃
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    omega

private theorem innerPair (k : ℕ) {d : ℕ} (hd : d ∈ innerDivisors k) :
    1 < d ∧ d < 6 ^ k ∧ ∃ e ∈ innerDivisors k, d * e = 6 ^ k := by
  have hmono := (pow_right_strictMono₀ (by decide : 1 < (6 : ℕ))).monotone
  have pair (i a b : ℕ) (hi : i < k) (ha : 1 < a) (ha' : a < 6) (hab : a * b = 6) :
      1 < a * 6 ^ i ∧ a * 6 ^ i < 6 ^ k ∧
        (a * 6 ^ i) * (b * 6 ^ (k - 1 - i)) = 6 ^ k := by
    have hbounds := layerBounds i a ha ha'
    have hone : 1 ≤ (6 : ℕ) ^ i := by simpa using hmono (Nat.zero_le i)
    have hle := hmono (Nat.succ_le_of_lt hi)
    have hexp : i + (k - 1 - i) + 1 = k := by omega
    refine ⟨lt_of_le_of_lt hone hbounds.1, lt_of_lt_of_le hbounds.2 hle, ?_⟩
    calc
      (a * 6 ^ i) * (b * 6 ^ (k - 1 - i)) =
          (6 ^ i * 6 ^ (k - 1 - i)) * (a * b) := by ac_rfl
      _ = 6 ^ k := by rw [hab, ← pow_add, ← pow_succ, hexp]
  rcases Finset.mem_union.mp hd with h₂ | h₃
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₂
    have hik := Finset.mem_range.mp hi
    obtain ⟨hlo, hhi, he⟩ := pair i 2 3 hik (by decide) (by decide) (by decide)
    refine ⟨hlo, hhi, 3 * 6 ^ (k - 1 - i), ?_, he⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₃
    have hik := Finset.mem_range.mp hi
    obtain ⟨hlo, hhi, he⟩ := pair i 3 2 hik (by decide) (by decide) (by decide)
    refine ⟨hlo, hhi, 2 * 6 ^ (k - 1 - i), ?_, he⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩)

private theorem sixPowStrong (k : ℕ) (hk : 0 < k) :
    q41StronglyPseudoperfect (6 ^ k) := by
  let n : ℕ := 6 ^ k
  have hn : 1 < n := by
    simpa [n] using (pow_right_strictMono₀ (by decide : 1 < (6 : ℕ))) hk
  have hn' : 0 < n := by omega
  let S₀ := insert 1 (innerDivisors k)
  let S₁ := insert n S₀
  have h₀ : S₀ ⊆ n.properDivisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩
    · obtain ⟨_, hlt, e, _, he⟩ := innerPair k hd
      exact Nat.mem_properDivisors.mpr ⟨⟨e, he.symm⟩, hlt⟩
  have hn₀ : n ∉ S₀ := fun h => Nat.lt_irrefl n (Nat.mem_properDivisors.mp (h₀ h)).2
  have hsum₀ : ∑ d ∈ S₀, d = n := by
    rw [Finset.sum_insert (s := innerDivisors k)
      (fun h => Nat.lt_irrefl 1 (innerPair k h).1), add_comm, sumInner]
  have h₁ : S₁ ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn'.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (h₀ hd)).1, hn'.ne'⟩
  have hclosed : ∀ d ∈ S₁, n / d ∈ S₁ := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [Nat.div_self hn']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · rw [Nat.div_one]
        exact Finset.mem_insert_self n _
      · obtain ⟨hlt, _, e, he, hprod⟩ := innerPair k hd
        have hdiv : n / d = e := by
          calc
            n / d = d * e / d := by rw [hprod]
            _ = e := Nat.mul_div_cancel_left e (by omega)
        rw [hdiv]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
  refine ⟨hn', ⟨S₀, h₀, hsum₀⟩, S₁, h₁, ?_, ?_⟩
  · intro d hd
    refine ⟨hclosed d, fun h => ?_⟩
    have hprod := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    have hinvol : n / (n / d) = d := by
      calc
        n / (n / d) = (n / d * d) / (n / d) :=
          congrArg (fun x => x / (n / d)) hprod.symm
        _ = d := Nat.mul_div_cancel_left d (Nat.pos_of_mem_divisors (h₁ h))
    simpa only [hinvol] using hclosed (n / d) h
  · rw [Finset.sum_insert hn₀, hsum₀, two_mul]

/-- The even powers of 6 give infinitely many strongly pseudoperfect squares. -/
theorem wishpool_solution : wishpool_target_prop := by
  let f (k : ℕ) : ℕ := 6 ^ (2 * (k + 1))
  have hf : Function.Injective f := by
    intro i j hij
    have heq := (pow_right_strictMono₀ (by decide : 1 < (6 : ℕ))).injective hij
    omega
  apply Set.infinite_of_injective_forall_mem hf
  intro k
  refine ⟨⟨6 ^ (k + 1), ?_⟩, sixPowStrong _ (by omega)⟩
  change 6 ^ (2 * (k + 1)) = 6 ^ (k + 1) * 6 ^ (k + 1)
  rw [two_mul, pow_add]
