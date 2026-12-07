module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageGeometry
public import LeapsInBounds.Proofs.BookRamsey611.StatePruning

@[expose] public section

/-!
# Excluding two vertices of red degree 15 and 33 of red degree 16
-/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private structure TwoLow (A : V → V → ℤ) (a b : V) : Prop where
  ne : a ≠ b
  first : dev A a = -1
  second : dev A b = -1
  other : ∀ i, i ≠ a → i ≠ b → dev A i = 0

private theorem TwoLow.swap {a b : V} (p : TwoLow A a b) : TwoLow A b a :=
  ⟨p.ne.symm, p.second, p.first, fun i hib hia => p.other i hia hib⟩

private theorem TwoLow.row {a b : V} (p : TwoLow A a b) (i : V) :
    rowDeficit A i = -2 * dev A i - (dev A i)^2 + 2 * (A i a + A i b) := by
  have hx (j : V) : dev A j = (if j = a then -1 else 0) + (if j = b then -1 else 0) := by
    by_cases hja : j = a
    · subst j
      simp [p.first, p.ne]
    by_cases hjb : j = b
    · subst j
      simp [p.second, p.ne.symm]
    simp [p.other j hja hjb, hja, hjb]
  have hs : devSum A = -2 := by
    simp [devSum, hx, Finset.sum_add_distrib]
  have hw : (∑ j, A i j * dev A j) = -A i a - A i b := by
    simp [hx, mul_add, Finset.sum_add_distrib, mul_ite]
    ring
  rw [dev_row_identity, hs, hw]
  ring

private theorem low_red_deficit_bound (h : Avoiding A) {i j : V}
    (hi : dev A i = -1) (hj : dev A j = 0) (hr : A i j = 1) :
    3 + 4 * deficit A i j ≤ rowDeficit A i + rowDeficit A j := by
  have hb := pair_deficit_bound h (red_ne h hr)
  rw [hi, hj, signMatrix_offdiag A (red_ne h hr), hr] at hb
  norm_num at hb
  have ha := neg_le_abs (-(2 * deficit A i j) + -3)
  omega

private theorem low_blue_deficit_bound (h : Avoiding A) {i j : V} (hne : i ≠ j)
    (hi : dev A i = -1) (hj : dev A j = 0) (hb : A i j = 0) :
    4 * deficit A i j - 1 ≤ rowDeficit A i + rowDeficit A j := by
  have hbound := pair_deficit_bound h hne
  rw [hi, hj, signMatrix_offdiag A hne, hb] at hbound
  norm_num at hbound
  have ha := neg_le_abs (-(2 * deficit A i j) + 1)
  omega

private theorem TwoLow.edge_red (h : Avoiding A) {a b : V} (p : TwoLow A a b) :
    A a b = 1 := by
  rcases h.binary a b with hab | hab
  · have hrow : rowDeficit A a = 1 := by norm_num [p.row, p.first, h.loopless, hab]
    obtain ⟨j, hj, hodd⟩ := odd_deviation_has_odd_red_pair h a (by norm_num [p.first])
    have hr : A a j = 1 := by simpa [neighbors] using hj
    have hjb : j ≠ b := by
      intro he
      subst j
      omega
    have hjz := p.other j (red_ne h hr).symm hjb
    have hbound := low_red_deficit_bound h p.first hjz hr
    have hrowj := p.row j
    have hn := deficit_nonnegative h a j
    rcases h.binary j a with hja | hja <;> rcases h.binary j b with hjb' | hjb' <;>
      norm_num [hjz, hja, hjb'] at hrowj <;> omega
  · exact hab

private theorem low_mem_bluePages {a b x : V} :
    x ∈ bluePages A a b ↔ a ≠ x ∧ b ≠ x ∧ A a x = 0 ∧ A b x = 0 := by
  simp only [bluePages, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ha : a = x <;> by_cases hb : b = x <;> simp [blueAdj, ha, hb]

private theorem TwoLow.endpoint_row (h : Avoiding A) {a b : V} (p : TwoLow A a b)
    (hab : A a b = 1) : rowDeficit A a = 3 := by
  norm_num [p.row, p.first, h.loopless, hab]

private theorem TwoLow.blue_page_row (h : Avoiding A) {a b f : V} (p : TwoLow A a b)
    (hf : f ∈ bluePages A a b) : rowDeficit A f = 0 := by
  obtain ⟨hfa, hfb, ha, hb⟩ := low_mem_bluePages.mp hf
  norm_num [p.row, p.other f hfa.symm hfb.symm, h.symm f a, h.symm f b, ha, hb]

private theorem TwoLow.red_page_dev (h : Avoiding A) {a b c : V} (p : TwoLow A a b)
    (hc : c ∈ redPages A a b) : dev A c = 0 :=
  p.other c (red_ne h (mem_redPages.mp hc).1).symm (red_ne h (mem_redPages.mp hc).2).symm

private theorem TwoLow.recipient_of_pos (h : Avoiding A) {a b j : V} (p : TwoLow A a b)
    (hab : A a b = 1) (hjb : j ≠ b) (hd : 0 < deficit A a j) :
    deficit A a j = 1 ∧ A b j = 1 := by
  have haj : a ≠ j := by
    rintro rfl
    simp [deficit_diag h] at hd
  have hjz := p.other j haj.symm hjb
  have hrow := p.row j
  have ha := p.endpoint_row h hab
  rw [hjz, h.symm j a, h.symm j b] at hrow
  norm_num at hrow
  rcases h.binary a j with hr | hr
  · have hh := low_blue_deficit_bound h haj p.first hjz hr
    have hp := (pair_deficit_le_row h a j).2
    rcases h.binary b j with hz | ho <;> omega
  · have hh := low_red_deficit_bound h p.first hjz hr
    rcases h.binary b j with hz | ho <;> omega

private theorem red_degree_on_ge_entry (h : Avoiding A) {s : Finset V} {c x : V}
    (hx : x ∈ s) : A c x ≤ redDegreeOn A s c :=
  Finset.single_le_sum (fun y _ => entry_nonnegative h c y) hx

private theorem TwoLow.red_page_independent (h : Avoiding A) {a b c : V}
    (p : TwoLow A a b) (hab : A a b = 1) (hc : c ∈ redPages A a b) :
    redDegreeOn A (redPages A a b) c = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  rcases h.binary c d with hz | hr
  · exact hz
  exfalso
  have hbound := red_red_page_pair_bound h hab hc hd hr
  have hc' := red_degree_on_ge_entry h (c := c) hd
  have hd' := red_degree_on_ge_entry h (c := d) hc
  rw [h.symm d c, hr] at hd'
  rw [hr] at hc'
  have ht := deficit_nonnegative h a b
  have hdc := red_page_deficit_nonnegative h a b c
  have hdd := red_page_deficit_nonnegative h a b d
  rw [p.first, p.second, p.red_page_dev h hc, p.red_page_dev h hd] at hbound
  omega

private theorem TwoLow.red_degree_on_blue_pages (h : Avoiding A) {a b c : V}
    (p : TwoLow A a b) (hab : A a b = 1) (hc : c ∈ redPages A a b) :
    redDegreeOn A (bluePages A a b) c = 6 + deficit A a c + deficit A b c := by
  rw [blue_pages_red_degree h hab hc, p.red_page_dev h hc, p.red_page_independent h hab hc]
  unfold redPageDeficit
  ring

private theorem TwoLow.red_degree_on_blue_pages_le (h : Avoiding A) {a b c : V}
    (p : TwoLow A a b) (hab : A a b = 1) (hc : c ∈ redPages A a b) :
    redDegreeOn A (bluePages A a b) c ≤ 8 := by
  have hca := (mem_redPages.mp hc).1
  have hcb := (mem_redPages.mp hc).2
  have hba := (h.symm b a).trans hab
  have ha : deficit A a c ≤ 1 := by
    by_cases ht : 0 < deficit A a c
    · exact (p.recipient_of_pos h hab (red_ne h hcb).symm ht).1.le
    · omega
  have hb : deficit A b c ≤ 1 := by
    by_cases ht : 0 < deficit A b c
    · exact (p.swap.recipient_of_pos h hba (red_ne h hca).symm ht).1.le
    · omega
  have hdegree := p.red_degree_on_blue_pages h hab hc
  omega

-- In a clean row the commutator counts deficit units at red neighbors of the row vertex.
private theorem clean_row_commutator (h : Avoiding A) {f j : V} (hf : rowDeficit A f = 0) :
    rowDeficit A j - 2 * (∑ k, A f k * deficit A j k) =
      (dev A f - dev A j) * (1 - (3 + dev A f + dev A j) * signMatrix A f j) := by
  have hcomm := deficit_commutator h f j
  simp only [Matrix.sub_apply, Matrix.mul_apply, deficitMatrix, Matrix.of_apply,
    clean_deficit_zero h f hf, zero_mul, Finset.sum_const_zero, sub_zero] at hcomm
  have hsum : (∑ k, shiftedSignMatrix A f k * deficit A k j) =
      rowDeficit A j - 2 * (∑ k, A f k * deficit A j k) := by
    calc
      _ = ∑ k, (1 - 2 * A f k) * deficit A j k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [deficit_symm h.symm k j]
        by_cases hk : f = k
        · subst k
          simp [deficit_symm h.symm j f, clean_deficit_zero h f hf]
        · rw [shiftedSignMatrix_offdiag A hk, signMatrix_offdiag A hk]
      _ = _ := by
        simp only [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum,
          rowDeficit]
  rwa [hsum] at hcomm

private def deficitRecipients (A : V → V → ℤ) (a b : V) : Finset V :=
  (Finset.univ.erase b).filter (fun j => 0 < deficit A a j)

private theorem mem_deficitRecipients {a b j : V} :
    j ∈ deficitRecipients A a b ↔ j ≠ b ∧ 0 < deficit A a j := by
  simp [deficitRecipients]

private theorem TwoLow.sum_recipients (h : Avoiding A) {a b : V} (p : TwoLow A a b)
    (hab : A a b = 1) (w : V → ℤ) :
    (∑ j, w j * deficit A a j) = w b * deficit A a b + ∑ j ∈ deficitRecipients A a b, w j := by
  have hrest : (∑ j ∈ Finset.univ.erase b, w j * deficit A a j) =
      ∑ j ∈ deficitRecipients A a b, w j := by
    simp only [deficitRecipients, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjp : 0 < deficit A a j
    · norm_num [(p.recipient_of_pos h hab (Finset.mem_erase.mp hj).1 hjp).1]
    · have hzero : deficit A a j = 0 := by have := deficit_nonnegative h a j; omega
      simp [hzero]
  rw [← hrest, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ b)]

private theorem TwoLow.recipients_card (h : Avoiding A) {a b : V} (p : TwoLow A a b)
    (hab : A a b = 1) : ((deficitRecipients A a b).card : ℤ) = 3 - deficit A a b := by
  have hs := p.sum_recipients h hab (fun _ => 1)
  have hr := p.endpoint_row h hab
  simp at hs
  change rowDeficit A a = _ at hs
  omega

private theorem TwoLow.blue_page_counts_recipients (h : Avoiding A) {a b f : V}
    (p : TwoLow A a b) (hab : A a b = 1) (hf : f ∈ bluePages A a b) :
    redDegreeOn A (deficitRecipients A a b) f = 2 := by
  have hc := clean_row_commutator h (j := a) (p.blue_page_row h hf)
  obtain ⟨hfa, hfb, ha, hb⟩ := low_mem_bluePages.mp hf
  rw [p.other f hfa.symm hfb.symm, p.first, p.endpoint_row h hab,
    signMatrix_offdiag A hfa.symm, h.symm f a, ha, p.sum_recipients h hab (A f), h.symm f b, hb] at hc
  change (∑ j ∈ deficitRecipients A a b, A f j) = _
  omega

private theorem red_on_all_of_degree_eq_card (h : Avoiding A) {s : Finset V} {i j : V}
    (hj : j ∈ s) (hcount : redDegreeOn A s i = (s.card : ℤ)) : A i j = 1 := by
  have hrest := red_degree_on_le_card h (s.erase j) i
  have hsum := Finset.sum_erase_add s (A i) hj
  have hcard := Finset.card_erase_add_one hj
  rcases h.binary i j with hz | ho
  · unfold redDegreeOn at hcount hrest
    omega
  · exact ho

private theorem common_ge_card_of_red_on (h : Avoiding A) {s : Finset V} {i j : V}
    (hi : ∀ f ∈ s, A i f = 1) (hj : ∀ f ∈ s, A j f = 1) :
    (s.card : ℤ) ≤ common A i j := by
  calc
    (s.card : ℤ) = ∑ f ∈ s, (1 : ℤ) := by simp
    _ = ∑ f ∈ s, A i f * A f j := by
      exact Finset.sum_congr rfl (fun f hf => by simp [hi f hf, h.symm f j, hj f hf])
    _ ≤ common A i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ =>
        mul_nonneg (entry_nonnegative h i f) (entry_nonnegative h f j))

private theorem common_le_nine_of_dev_zero (h : Avoiding A) {i j : V} (hne : i ≠ j)
    (hi : dev A i = 0) (hj : dev A j = 0) : common A i j ≤ 9 := by
  rcases h.binary i j with hb | hr
  · have hn := deficit_nonnegative h i j
    rw [blue_pair_red_common i j hne hb, hi, hj]
    omega
  · have := h.red_cap i j hr
    omega

private theorem TwoLow.edge_deficit_zero (h : Avoiding A) {a b : V} (p : TwoLow A a b)
    (hab : A a b = 1) : deficit A a b = 0 := by
  let F := bluePages A a b
  let S := deficitRecipients A a b
  have hfcard : (F.card : ℤ) = 10 - deficit A a b := by
    norm_num [F, blue_pages_card h hab, p.first, p.second]
  have hscard := p.recipients_card h hab
  have ht := deficit_nonnegative h a b
  have ht' := (pair_deficit_le_row h a b).1.trans_eq (p.endpoint_row h hab)
  obtain ⟨f, hf⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have htwo := p.blue_page_counts_recipients h hab hf
  have hle := red_degree_on_le_card h S f
  change (S.card : ℤ) = _ at hscard
  change redDegreeOn A S f = _ at htwo
  by_contra ht0
  -- The edge uses one unit, so every blue page sees both of the other recipients in red.
  have ht1 : deficit A a b = 1 := by omega
  have hsred (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ F) : A x y = 1 := by
    rw [h.symm x y]
    apply red_on_all_of_degree_eq_card h hx
    have := p.blue_page_counts_recipients h hab hy
    change redDegreeOn A S y = 2 at this
    omega
  have hsdev (x : V) (hx : x ∈ S) : dev A x = 0 := by
    obtain ⟨hxb, hxp⟩ := mem_deficitRecipients.mp hx
    refine p.other x (fun he => ?_) hxb
    subst x
    simp [deficit_diag h] at hxp
  have hsother (x : V) (hx : x ∈ S) : A x b = 1 := by
    obtain ⟨hxb, hxp⟩ := mem_deficitRecipients.mp hx
    exact (h.symm x b).trans (p.recipient_of_pos h hab hxb hxp).2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hbF : b ∉ F := fun hf' => (low_mem_bluePages.mp hf').2.1 rfl
  have hc (z : V) (hz : z ∈ S) (v : V) (hv : v ∈ insert b F) : A z v = 1 := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hsother z hz
    · exact hsred z hz v hv
  have hl := common_ge_card_of_red_on h (hc x hx) (hc y hy)
  rw [Finset.card_insert_of_notMem hbF] at hl
  have hu := common_le_nine_of_dev_zero h hxy (hsdev x hx) (hsdev y hy)
  omega

private def blueDeficitRecipients (A : V → V → ℤ) (a b : V) : Finset V :=
  (deficitRecipients A a b).filter (fun j => A a j = 0)

private theorem mem_blueDeficitRecipients {a b j : V} :
    j ∈ blueDeficitRecipients A a b ↔ (j ≠ b ∧ 0 < deficit A a j) ∧ A a j = 0 := by
  simp [blueDeficitRecipients, mem_deficitRecipients]

private theorem red_deficit_as_weighted_sum (h : Avoiding A) (a : V) :
    redRowDeficit A a = ∑ j, A a j * deficit A a j := by
  rw [redRowDeficit, neighbors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary a j with hz | hz <;> simp [hz]

private theorem TwoLow.blue_recipients_card (h : Avoiding A) {a b : V} (p : TwoLow A a b)
    (hab : A a b = 1) (ht : deficit A a b = 0) : (blueDeficitRecipients A a b).card = 2 := by
  let F := bluePages A a b
  let S := deficitRecipients A a b
  let B := blueDeficitRecipients A a b
  have hfcard : (F.card : ℤ) = 10 := by norm_num [F, blue_pages_card h hab, p.first, p.second, ht]
  have hscard : (S.card : ℤ) = 3 := by simpa [S, ht] using p.recipients_card h hab
  have hred : redRowDeficit A a = redDegreeOn A S a := by
    rw [red_deficit_as_weighted_sum h a, p.sum_recipients h hab (A a), ht, mul_zero, zero_add]
    rfl
  have hodd := red_row_deficit_mod_two h a
  rw [hred, p.first] at hodd
  have hredle := red_degree_on_le_card h S a
  have hrednonneg := red_degree_on_nonnegative h S a
  have hredlt : redDegreeOn A S a < 3 := by
    by_contra hn
    -- If all three recipients are red pages, count their red edges to the blue pages twice.
    have hredall : redDegreeOn A S a = (S.card : ℤ) := by omega
    have hsum : (∑ j ∈ S, redDegreeOn A F j) = 20 := by
      calc
        _ = ∑ f ∈ F, redDegreeOn A S f := by
          unfold redDegreeOn
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun j _ => h.symm j f))
        _ = ∑ _f ∈ F, (2 : ℤ) := Finset.sum_congr rfl (fun _ hf => p.blue_page_counts_recipients h hab hf)
        _ = 20 := by norm_num [hfcard]
    have hmin (j : V) (hj : j ∈ S) : (7 : ℤ) ≤ redDegreeOn A F j := by
      obtain ⟨hjb, hp⟩ := mem_deficitRecipients.mp hj
      obtain ⟨hunit, hbj⟩ := p.recipient_of_pos h hab hjb hp
      have haj := red_on_all_of_degree_eq_card h hj hredall
      have hc : j ∈ redPages A a b := mem_redPages.mpr ⟨haj, hbj⟩
      have hdegree : redDegreeOn A F j = 6 + deficit A a j + deficit A b j :=
        p.red_degree_on_blue_pages h hab hc
      have := deficit_nonnegative h b j
      omega
    have hsumle := Finset.sum_le_sum hmin
    rw [hsum] at hsumle
    norm_num [hscard] at hsumle
  have hbcard : (B.card : ℤ) = (S.card : ℤ) - redDegreeOn A S a := by
    calc
      _ = ∑ _j ∈ B, (1 : ℤ) := by simp
      _ = ∑ j ∈ S, (1 - A a j) := by
        change (∑ j ∈ S.filter (fun j => A a j = 0), (1 : ℤ)) = _
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun j _ => by
          rcases h.binary a j with hz | hz <;> norm_num [hz])
      _ = _ := by simp [redDegreeOn, Finset.sum_sub_distrib]
  change B.card = 2
  omega

private theorem sum_weighted_deficits_of_two (h : Avoiding A) {x a w : V} (haw : a ≠ w)
    (hr : rowDeficit A x = 2) (ha : deficit A x a = 1) (hw : 0 < deficit A x w)
    (term : V → ℤ) : (∑ j, term j * deficit A x j) = term a + term w := by
  let rest := ((Finset.univ : Finset V).erase a).erase w
  have hwmem : w ∈ (Finset.univ : Finset V).erase a := by simp [haw.symm]
  have hsum (g : V → ℤ) : (∑ j ∈ rest, g j) + g w + g a = ∑ j, g j := by
    change (∑ j ∈ ((Finset.univ : Finset V).erase a).erase w, g j) + g w + g a = _
    rw [Finset.sum_erase_add _ _ hwmem, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hdef := hsum (deficit A x)
  change (∑ j ∈ rest, deficit A x j) + deficit A x w + deficit A x a = rowDeficit A x at hdef
  have hn : 0 ≤ ∑ j ∈ rest, deficit A x j := Finset.sum_nonneg (fun j _ => deficit_nonnegative h x j)
  have hw1 : deficit A x w = 1 := by omega
  have hzero (j : V) (hj : j ∈ rest) : term j * deficit A x j = 0 := by
    have hle := Finset.single_le_sum (f := deficit A x) (fun j _ => deficit_nonnegative h x j) hj
    have hz := deficit_nonnegative h x j
    have hd : deficit A x j = 0 := by omega
    rw [hd, mul_zero]
  rw [← hsum, Finset.sum_eq_zero hzero, hw1, ha, mul_one, mul_one, zero_add, add_comm]

private theorem TwoLow.blue_recipient_partner (h : Avoiding A) {a b x : V}
    (p : TwoLow A a b) (hab : A a b = 1) (hx : x ∈ blueDeficitRecipients A a b) :
    ∃ w, dev A w = 0 ∧ 0 < deficit A x w ∧ ∀ f ∈ bluePages A a b, A w f = 1 := by
  obtain ⟨⟨hxb, hxp⟩, hax⟩ := mem_blueDeficitRecipients.mp hx
  obtain ⟨hax1, hbx⟩ := p.recipient_of_pos h hab hxb hxp
  have hxa : x ≠ a := by
    rintro rfl
    simp [deficit_diag h] at hxp
  have hxd := p.other x hxa hxb
  have hrow : rowDeficit A x = 2 := by norm_num [p.row, hxd, h.symm x a, h.symm x b, hax, hbx]
  have hxa1 := (deficit_symm h.symm x a).trans hax1
  have hblue : a ∈ neighbors (blueAdj A) x := by
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [blueAdj, hxa, h.symm x a, hax]
  have hbluege : 1 ≤ blueRowDeficit A x := by
    rw [← hxa1]
    exact Finset.single_le_sum (fun j _ => deficit_nonnegative h x j) hblue
  have hredge : 0 ≤ redRowDeficit A x := Finset.sum_nonneg (fun j _ => deficit_nonnegative h x j)
  have hparity := blue_row_deficit_mod_two h x
  have hparts := red_add_blue_row_deficit h x
  have hredzero : redRowDeficit A x = 0 := by omega
  have hred : b ∈ neighbors A x := by simp [neighbors, h.symm x b, hbx]
  have hxbzero : deficit A x b ≤ 0 := by
    rw [← hredzero]
    exact Finset.single_le_sum (fun j _ => deficit_nonnegative h x j) hred
  have hsum := Finset.sum_erase_add (Finset.univ : Finset V) (deficit A x) (Finset.mem_univ a)
  change _ + deficit A x a = rowDeficit A x at hsum
  obtain ⟨w, hw, hwp⟩ : ∃ w ∈ Finset.univ.erase a, 0 < deficit A x w := by
    by_contra! hnone
    have hnonpos := Finset.sum_nonpos hnone
    omega
  have hwa := (Finset.mem_erase.mp hw).1
  have hwb : w ≠ b := by rintro rfl; omega
  refine ⟨w, p.other w hwa hwb, hwp, ?_⟩
  intro f hf
  obtain ⟨hfa, hfb, hfa0, _⟩ := low_mem_bluePages.mp hf
  have hc := clean_row_commutator h (j := x) (p.blue_page_row h hf)
  rw [p.other f hfa.symm hfb.symm, hxd, hrow, sum_weighted_deficits_of_two h hwa.symm hrow hxa1 hwp (A f),
    h.symm f a, hfa0] at hc
  rw [h.symm w f]
  omega

private theorem TwoLow.excluded (h : Avoiding A) {a b : V} (p : TwoLow A a b) : False := by
  let F := bluePages A a b
  let B₁ := blueDeficitRecipients A a b
  let B₂ := blueDeficitRecipients A b a
  have hab := p.edge_red h
  have hba := (h.symm b a).trans hab
  have ht := p.edge_deficit_zero h hab
  have ht' := (deficit_symm h.symm b a).trans ht
  have hfcard : (F.card : ℤ) = 10 := by norm_num [F, blue_pages_card h hab, p.first, p.second, ht]
  have hB₁ : B₁.card = 2 := p.blue_recipients_card h hab ht
  have hB₂ : B₂.card = 2 := p.swap.blue_recipients_card h hba ht'
  have hdis : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    obtain ⟨⟨hjb, hxp⟩, _⟩ := mem_blueDeficitRecipients.mp h₁
    have hred := (p.recipient_of_pos h hab hjb hxp).2
    have hblue := (mem_blueDeficitRecipients.mp h₂).2
    omega
  let B := B₁ ∪ B₂
  have hB : B.card = 4 := by simp [B, Finset.card_union_of_disjoint hdis, hB₁, hB₂]
  have hFswap : bluePages A b a = F := by
    ext f
    change (f ∈ bluePages A b a) ↔ f ∈ bluePages A a b
    rw [low_mem_bluePages, low_mem_bluePages]
    tauto
  have hpartner (x : V) (hx : x ∈ B) :
      ∃ w, dev A w = 0 ∧ 0 < deficit A x w ∧ ∀ f ∈ F, A w f = 1 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact p.blue_recipient_partner h hab hx
    · simpa only [hFswap] using p.swap.blue_recipient_partner h hba hx
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨w, hwz, _, hwall⟩ := hpartner x hx
  -- All four recipients need the same second partner, because two such partners would share ten red neighbors.
  have huniq (v : V) (hvz : dev A v = 0) (hv : ∀ f ∈ F, A v f = 1) : v = w := by
    by_contra hn
    have hge := common_ge_card_of_red_on h hv hwall
    have hle := common_le_nine_of_dev_zero h hn hvz hwz
    omega
  have hwrow : rowDeficit A w ≤ 2 := by
    have hwdeg : redDegreeOn A F w = (F.card : ℤ) := by
      unfold redDegreeOn
      rw [Finset.sum_congr rfl hwall]
      simp
    have hnc : w ∉ redPages A a b := by
      intro hc
      have hle := p.red_degree_on_blue_pages_le h hab hc
      change redDegreeOn A F w ≤ 8 at hle
      omega
    have hrow := p.row w
    rw [hwz, h.symm w a, h.symm w b] at hrow
    rcases h.binary a w with ha | ha <;> rcases h.binary b w with hb | hb
    · omega
    · omega
    · omega
    · exact (hnc (mem_redPages.mpr ⟨ha, hb⟩)).elim
  have hunit (j : V) (hj : j ∈ B) : (1 : ℤ) ≤ deficit A w j := by
    obtain ⟨v, hvz, hp, hall⟩ := hpartner j hj
    rw [huniq v hvz hall, deficit_symm h.symm j w] at hp
    omega
  have hsum : (B.card : ℤ) ≤ rowDeficit A w := by
    calc
      _ = ∑ _j ∈ B, (1 : ℤ) := by simp
      _ ≤ ∑ j ∈ B, deficit A w j := Finset.sum_le_sum hunit
      _ ≤ rowDeficit A w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun j _ _ => deficit_nonnegative h w j)
  omega

/-- A coloring with exactly two degree-15 vertices and all others degree 16 cannot avoid the books. -/
theorem twoLowVertices_excluded (h : Avoiding A) {a b : V} (hab : a ≠ b)
    (ha : dev A a = -1) (hb : dev A b = -1)
    (hother : ∀ i, i ≠ a → i ≠ b → dev A i = 0) : False :=
  TwoLow.excluded h ⟨hab, ha, hb, hother⟩

/-- The profile with two vertices of degree 15 and 33 vertices of degree 16. -/
def twoLowProfile : Profile :=
  profileDeviations.map (fun x => (x, if x = -1 then 2 else if x = 0 then 33 else 0))

theorem twoLowProfile_excluded (h : Avoiding A) : profileOf A ≠ twoLowProfile := by
  intro hp
  have hcount (x : ℤ) (hx : x ∈ profileDeviations) :
      deviationCount A x = if x = -1 then 2 else if x = 0 then 33 else 0 := by
    have hmem : (x, deviationCount A x) ∈ twoLowProfile := by
      rw [← hp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    simp only [twoLowProfile, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨y, _, hyx, hy⟩ := hmem
    simpa only [hyx] using hy.symm
  have hclasses (i : V) : dev A i = -1 ∨ dev A i = 0 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hpos : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    by_contra! hnot
    have hzero := hcount _ hmem
    simp [hnot.1, hnot.2] at hzero
    omega
  let low := Finset.univ.filter (fun i : V => dev A i = -1)
  have hlow : low.card = 2 := by simpa [low, deviationCount] using hcount (-1) (by decide)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < low.card by omega)
  have hpair : low = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · rwa [Finset.mem_singleton.mp hi]
    · simp [hlow, hab]
  refine twoLowVertices_excluded h hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 ?_
  intro i hia hib
  rcases hclasses i with hi | hi
  · have hin : i ∈ low := by simp [low, hi]
    rw [hpair] at hin
    simp [hia, hib] at hin
  · exact hi

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.twoLowVertices_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.twoLowProfile_excluded
