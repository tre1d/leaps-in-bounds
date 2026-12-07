module

public import LeapsInBounds.Proofs.BookRamsey611.BookRamsey611

@[expose] public section

/-!
# Page counts on the three vertex sets of a red edge
-/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def redPages (A : V → V → ℤ) (a b : V) : Finset V :=
  Finset.univ.filter (fun x => A a x = 1 ∧ A b x = 1)

def bluePages (A : V → V → ℤ) (a b : V) : Finset V :=
  Finset.univ.filter (fun x => blueAdj A a x = 1 ∧ blueAdj A b x = 1)

def mixedPages (A : V → V → ℤ) (a b : V) : Finset V :=
  Finset.univ \ (({a, b} : Finset V) ∪ (redPages A a b ∪ bluePages A a b))

def redDegreeOn (A : V → V → ℤ) (s : Finset V) (c : V) : ℤ :=
  ∑ x ∈ s, A c x

def commonRedOn (A : V → V → ℤ) (s : Finset V) (c d : V) : ℤ :=
  ∑ x ∈ s, A c x * A d x

def redPageDeficit (A : V → V → ℤ) (a b c : V) : ℤ :=
  deficit A a c + deficit A b c

@[simp] theorem mem_redPages {a b x : V} :
    x ∈ redPages A a b ↔ A a x = 1 ∧ A b x = 1 := by
  simp [redPages]

private theorem mem_bluePages {a b x : V} :
    x ∈ bluePages A a b ↔ (a ≠ x ∧ A a x = 0) ∧ (b ≠ x ∧ A b x = 0) := by
  simp only [bluePages, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ha : a = x <;> by_cases hb : b = x <;>
    simp [blueAdj, ha, hb]

private theorem endpoints_not_mem_redPages (h : Avoiding A) (a b : V) :
    a ∉ redPages A a b ∧ b ∉ redPages A a b := by
  simp [h.loopless]

private theorem endpoints_not_mem_bluePages (a b : V) :
    a ∉ bluePages A a b ∧ b ∉ bluePages A a b := by
  simp [mem_bluePages]

private theorem sum_edge_parts (h : Avoiding A) {a b : V} (hab : A a b = 1)
    (w : V → ℤ) :
    (∑ x, w x) = w a + w b + (∑ x ∈ redPages A a b, w x) +
      (∑ x ∈ bluePages A a b, w x) + (∑ x ∈ mixedPages A a b, w x) := by
  have hpages : Disjoint (redPages A a b) (bluePages A a b) := by
    rw [Finset.disjoint_left]
    intro x hxr hxb
    have hr := mem_redPages.mp hxr
    have hb := mem_bluePages.mp hxb
    omega
  have hend : Disjoint ({a, b} : Finset V) (redPages A a b ∪ bluePages A a b) := by
    rw [Finset.disjoint_left]
    have hr := endpoints_not_mem_redPages h a b
    have hb := endpoints_not_mem_bluePages (A := A) a b
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [hr.1, hb.1]
    · rw [Finset.mem_singleton] at hx
      subst x
      simp [hr.2, hb.2]
  let s := ({a, b} : Finset V) ∪ (redPages A a b ∪ bluePages A a b)
  have hmix : Disjoint s (mixedPages A a b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hunion : s ∪ mixedPages A a b = Finset.univ := by
    ext x
    change (x ∈ s ∪ (Finset.univ \ s)) ↔ x ∈ Finset.univ
    simp
  rw [← hunion, Finset.sum_union hmix]
  dsimp only [s]
  rw [Finset.sum_union hend, Finset.sum_union hpages]
  simp [red_ne h hab]
  ring

private theorem page_card_eq_common (C : V → V → ℤ)
    (hs : ∀ i j, C i j = C j i) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (a b : V) :
    ((Finset.univ.filter (fun x => C a x = 1 ∧ C b x = 1)).card : ℤ) =
      common C a b := by
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => C a x = 1 ∧ C b x = 1), (1 : ℤ) := by
      simp
    _ = common C a b := by
      rw [Finset.sum_filter, common]
      apply Finset.sum_congr rfl
      intro x _
      rw [hs x b]
      rcases hbin a x with ha | ha <;> rcases hbin b x with hb | hb <;> simp [ha, hb]

theorem red_pages_card (h : Avoiding A) {a b : V} (hab : A a b = 1) :
    ((redPages A a b).card : ℤ) = 5 - deficit A a b := by
  rw [redPages, page_card_eq_common A h.symm h.binary, red_common h a b hab]

theorem blue_pages_card (h : Avoiding A) {a b : V} (hab : A a b = 1) :
    ((bluePages A a b).card : ℤ) = 8 - dev A a - dev A b - deficit A a b := by
  have hs (i j : V) : blueAdj A i j = blueAdj A j i := by
    by_cases he : i = j
    · subst j
      rfl
    · simp [blueAdj, he, Ne.symm he, h.symm i j]
  have hb (i j : V) : blueAdj A i j = 0 ∨ blueAdj A i j = 1 := by
    by_cases he : i = j
    · simp [blueAdj, he]
    · rcases h.binary i j with hr | hr <;> simp [blueAdj, he, hr]
  rw [bluePages, page_card_eq_common (blueAdj A) hs hb, red_pair_blue_common h a b hab]

theorem mixed_pages_card (h : Avoiding A) {a b : V} (hab : A a b = 1) :
    ((mixedPages A a b).card : ℤ) = 20 + dev A a + dev A b + 2 * deficit A a b := by
  have hparts := sum_edge_parts h hab (fun _ => 1)
  simp at hparts
  rw [red_pages_card h hab, blue_pages_card h hab] at hparts
  omega

theorem red_degree_on_le_card (h : Avoiding A) (s : Finset V) (c : V) :
    redDegreeOn A s c ≤ (s.card : ℤ) := by
  calc
    _ ≤ ∑ x ∈ s, (1 : ℤ) := Finset.sum_le_sum (fun x _ => by
      rcases h.binary c x with hx | hx <;> omega)
    _ = _ := by simp

theorem red_degree_on_nonnegative (h : Avoiding A) (s : Finset V) (c : V) :
    0 ≤ redDegreeOn A s c :=
  Finset.sum_nonneg (fun x _ => entry_nonnegative h c x)

theorem common_red_on_nonnegative (h : Avoiding A) (s : Finset V) (c d : V) :
    0 ≤ commonRedOn A s c d :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (entry_nonnegative h c x) (entry_nonnegative h d x))

theorem red_page_deficit_nonnegative (h : Avoiding A) (a b c : V) :
    0 ≤ redPageDeficit A a b c :=
  add_nonneg (deficit_nonnegative h a c) (deficit_nonnegative h b c)

/-- Equation (6), the red degree of a red page in the blue pages. -/
theorem blue_pages_red_degree (h : Avoiding A) {a b c : V} (hab : A a b = 1)
    (hc : c ∈ redPages A a b) :
    redDegreeOn A (bluePages A a b) c =
      6 + dev A c + redDegreeOn A (redPages A a b) c + redPageDeficit A a b c := by
  have hca := (mem_redPages.mp hc).1
  have hcb := (mem_redPages.mp hc).2
  have hab' : A b a = 1 := h.symm b a ▸ hab
  have hsum : redDegreeOn A (bluePages A a b) c =
      deg A c - common A a c - common A b c + redDegreeOn A (redPages A a b) c := by
    rw [redDegreeOn, bluePages, Finset.sum_filter, deg, common, common,
      redDegreeOn, redPages, Finset.sum_filter, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [h.symm x c]
    by_cases hxa : x = a
    · subst x
      simp [blueAdj, hab', h.loopless]
    by_cases hxb : x = b
    · subst x
      simp [blueAdj, hab, h.loopless]
    have hax := Ne.symm hxa
    have hbx := Ne.symm hxb
    rcases h.binary a x with ha | ha <;> rcases h.binary b x with hb | hb <;>
      simp [blueAdj, hax, hbx, ha, hb]
  rw [hsum, red_common h a c hca, red_common h b c hcb]
  unfold redPageDeficit dev
  ring

/-- Equation (6), the red degree of a red page in the mixed pages. -/
theorem mixed_pages_red_degree (h : Avoiding A) {a b c : V} (hab : A a b = 1)
    (hc : c ∈ redPages A a b) :
    redDegreeOn A (mixedPages A a b) c =
      8 - 2 * redDegreeOn A (redPages A a b) c - redPageDeficit A a b c := by
  have hca : A c a = 1 := h.symm c a ▸ (mem_redPages.mp hc).1
  have hcb : A c b = 1 := h.symm c b ▸ (mem_redPages.mp hc).2
  have hsum := sum_edge_parts h hab (A c)
  change deg A c = A c a + A c b + redDegreeOn A (redPages A a b) c +
    redDegreeOn A (bluePages A a b) c + redDegreeOn A (mixedPages A a b) c at hsum
  rw [hca, hcb, blue_pages_red_degree h hab hc] at hsum
  unfold dev at hsum
  omega

private theorem pair_common_lower_bound (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b) :
    2 + redDegreeOn A (bluePages A a b) c + redDegreeOn A (bluePages A a b) d -
        ((bluePages A a b).card : ℤ) + commonRedOn A (mixedPages A a b) c d ≤
      common A c d := by
  have hca : A c a = 1 := h.symm c a ▸ (mem_redPages.mp hc).1
  have hcb : A c b = 1 := h.symm c b ▸ (mem_redPages.mp hc).2
  have hda : A d a = 1 := h.symm d a ▸ (mem_redPages.mp hd).1
  have hdb : A d b = 1 := h.symm d b ▸ (mem_redPages.mp hd).2
  have hsum : common A c d = ∑ x, A c x * A d x := by
    exact Finset.sum_congr rfl (fun x _ => by rw [h.symm x d])
  rw [hsum, sum_edge_parts h hab, hca, hcb, hda, hdb]
  have hF : redDegreeOn A (bluePages A a b) c + redDegreeOn A (bluePages A a b) d -
      ((bluePages A a b).card : ℤ) ≤ commonRedOn A (bluePages A a b) c d := by
    unfold redDegreeOn commonRedOn
    rw [show ((bluePages A a b).card : ℤ) = ∑ x ∈ bluePages A a b, (1 : ℤ) by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    rcases h.binary c x with hx | hx <;> rcases h.binary d x with hy | hy <;>
      norm_num [hx, hy]
  have hC := common_red_on_nonnegative h (redPages A a b) c d
  unfold commonRedOn at *
  omega

/-- Equation (7), the common red neighbors in the mixed pages of a blue pair. -/
theorem blue_red_page_pair_bound (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b)
    (hcd : c ≠ d) (hb : A c d = 0) :
    commonRedOn A (mixedPages A a b) c d ≤
      3 - (dev A a + dev A b) - deficit A a b -
        redDegreeOn A (redPages A a b) c - redDegreeOn A (redPages A a b) d -
        redPageDeficit A a b c - redPageDeficit A a b d := by
  have hl := pair_common_lower_bound h hab hc hd
  have hn := deficit_nonnegative h c d
  rw [blue_pair_red_common c d hcd hb, blue_pages_red_degree h hab hc,
    blue_pages_red_degree h hab hd, blue_pages_card h hab] at hl
  omega

/-- Equation (8), the deviation sum of a red pair of red pages. -/
theorem red_red_page_pair_bound (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b)
    (hr : A c d = 1) :
    dev A c + dev A d ≤
      -1 - (dev A a + dev A b) - deficit A a b -
        redDegreeOn A (redPages A a b) c - redDegreeOn A (redPages A a b) d -
        redPageDeficit A a b c - redPageDeficit A a b d := by
  have hl := pair_common_lower_bound h hab hc hd
  have hz := common_red_on_nonnegative h (mixedPages A a b) c d
  have hh := h.red_cap c d hr
  rw [blue_pages_red_degree h hab hc, blue_pages_red_degree h hab hd,
    blue_pages_card h hab] at hl
  omega

end LeapsInBounds.Proofs.BookRamsey611
