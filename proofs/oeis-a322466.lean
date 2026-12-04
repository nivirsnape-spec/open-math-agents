import OMAStatements.S_oeis_a322466

-- Problem: A322466: Lexicographically first sequence of distinct positive integers
-- such that the a(n)-th digit after a(n) shares a(n)'s parity is a permutation of N+.
-- Proof: Characterize extendable prefixes via local consistency (ValidPrefix), construct
-- the lexicographically least Allowed sequence greedily, prove a logarithmic digit-length
-- bound via 2^k choices of digits in {1,2,3,4}, and derive a counting contradiction on
-- targets P(i) if any positive integer m were omitted.

namespace OMA.A322466Proof

open OMA.S_oeis_a322466

private def fromDigits (ds : List ℕ) : ℕ :=
  Nat.ofDigits 10 ds.reverse

private lemma ofDigits_lt_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons d tl ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d < 10 := hl d (by simp)
    have htl : Nat.ofDigits 10 tl < 10 ^ tl.length :=
      ih fun x hx => hl x (by simp [hx])
    omega

private lemma digits_fromDigits (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d < 10) :
    digits (fromDigits ds) = ds := by
  unfold digits fromDigits
  have h1 : ∀ d ∈ ds.reverse, d < 10 := by
    intro d hd
    exact (hds d (List.mem_reverse.mp hd)).2
  have h2 : ∀ h : ds.reverse ≠ [], ds.reverse.getLast h ≠ 0 := by
    intro h
    have hmem : ds.reverse.getLast h ∈ ds := List.mem_reverse.mp (List.getLast_mem h)
    have hge := (hds _ hmem).1
    omega
  rw [Nat.digits_ofDigits 10 (by norm_num) ds.reverse h1 h2, List.reverse_reverse]

private lemma fromDigits_pos (ds : List ℕ) (hne : ds ≠ [])
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d < 10) : 0 < fromDigits ds := by
  by_contra h0
  have hz : fromDigits ds = 0 := by omega
  have hd := digits_fromDigits ds hds
  rw [hz] at hd
  exact hne (by simpa [digits] using hd.symm)

private lemma fromDigits_lt_pow (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d < 10) :
    fromDigits ds < 10 ^ ds.length := by
  unfold fromDigits
  have h := ofDigits_lt_pow ds.reverse (fun d hd => (hds d (List.mem_reverse.mp hd)).2)
  simpa using h

private lemma fromDigits_mod_two (ds : List ℕ) (hne : ds ≠ []) :
    fromDigits ds % 2 = ds.getLast hne % 2 := by
  unfold fromDigits
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  conv_lhs => rw [← hsplit]
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
  omega

private lemma digits_length_pos {n : ℕ} (hn : 0 < n) : 0 < (digits n).length := by
  unfold digits
  rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) (by omega)]
  omega

private lemma digits_length_le_of_lt {n k : ℕ} (h : n < 10 ^ k) : (digits n).length ≤ k := by
  by_cases hn : n = 0
  · subst hn
    simp [digits]
  · unfold digits
    rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) hn]
    have hlog : Nat.log 10 n < k := Nat.log_lt_of_lt_pow hn h
    omega

private lemma digits_length_gt_of_pow_le {n k : ℕ} (h : 10 ^ k ≤ n) : k < (digits n).length := by
  have hn : n ≠ 0 := by
    have hp : 0 < 10 ^ k := by positivity
    omega
  unfold digits
  rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) hn]
  have hlog : k ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) h
  omega

private lemma list_get_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (j : Fin l₁.length) : l₁.get j = l₂.get ⟨j.val, h ▸ j.isLt⟩ := by
  subst h
  rfl

private lemma startOf_zero (a : ℕ → ℕ) : startOf a 0 = 0 := by
  simp [startOf]

private lemma startOf_succ (a : ℕ → ℕ) (i : ℕ) :
    startOf a (i + 1) = startOf a i + (digits (a i)).length :=
  Finset.sum_range_succ _ i

private lemma startOf_strictMono {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) :
    StrictMono (startOf a) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [startOf_succ]
  have hlen := digits_length_pos (hpos i)
  omega

private lemma startOf_mono (a : ℕ → ℕ) : Monotone (startOf a) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma startOf_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    startOf a n = startOf b n := by
  unfold startOf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

private lemma digitAt_unique {a : ℕ → ℕ} {k d1 d2 : ℕ}
    (h1 : DigitAt a k d1) (h2 : DigitAt a k d2) : d1 = d2 := by
  rcases h1 with ⟨i1, j1, hk1, hd1⟩
  rcases h2 with ⟨i2, j2, hk2, hd2⟩
  have hi : i1 = i2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : startOf a (i1 + 1) ≤ startOf a i2 := startOf_mono a (by omega)
      rw [startOf_succ] at hle
      have hj1 := j1.isLt
      omega
    · have hle : startOf a (i2 + 1) ≤ startOf a i1 := startOf_mono a (by omega)
      rw [startOf_succ] at hle
      have hj2 := j2.isLt
      omega
  subst hi
  have hj : j1 = j2 := Fin.ext (by omega)
  subst hj
  rw [← hd1, hd2]

private lemma exists_digitAt {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (k : ℕ) :
    ∃ (i : ℕ) (j : Fin (digits (a i)).length), startOf a i + j.val = k := by
  have hsm := startOf_strictMono hpos
  have hex : ∃ i : ℕ, k < startOf a (i + 1) := by
    refine ⟨k, ?_⟩
    have hle : k + 1 ≤ startOf a (k + 1) := hsm.id_le (k + 1)
    omega
  classical
  let i := Nat.find hex
  have hlt : k < startOf a (i + 1) := Nat.find_spec hex
  have hle : startOf a i ≤ k := by
    cases hi : i with
    | zero =>
      rw [startOf_zero]
      exact Nat.zero_le k
    | succ i' =>
      have hnot : ¬ k < startOf a (i' + 1) := Nat.find_min hex (by omega)
      omega
  rw [startOf_succ] at hlt
  refine ⟨i, ⟨k - startOf a i, by omega⟩, by dsimp; omega⟩

private lemma getD_append_left : ∀ (L M : List ℕ) (i : ℕ), i < L.length →
    (L ++ M).getD i 0 = L.getD i 0
  | [], _, _, hi => by simp at hi
  | x :: xs, M, 0, _ => by simp
  | x :: xs, M, i + 1, hi => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_append_left xs M i (by simp at hi; omega)

private lemma getD_append_right : ∀ (L : List ℕ) (x : ℕ),
    (L ++ [x]).getD L.length 0 = x
  | [], x => by simp
  | _ :: xs, x => by
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact getD_append_right xs x

private lemma getD_mem_of_lt : ∀ (L : List ℕ) (i : ℕ), i < L.length → L.getD i 0 ∈ L
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => by simp
  | _ :: xs, i + 1, hi => by
    simp only [List.getD_cons_succ, List.mem_cons]
    exact Or.inr (getD_mem_of_lt xs i (by simp at hi; omega))

private lemma mem_iff_exists_getD : ∀ (L : List ℕ) (x : ℕ),
    x ∈ L ↔ ∃ i < L.length, L.getD i 0 = x
  | [], x => by simp
  | y :: ys, x => by
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getD ys x).mp hmem
        exact ⟨i + 1, by simp; omega, by simpa using heq⟩
    · rintro ⟨i, hi, heq⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at heq
        subst heq
        simp
      | succ i =>
        simp only [List.getD_cons_succ] at heq
        exact List.mem_cons_of_mem y ((mem_iff_exists_getD ys x).mpr ⟨i, by simp at hi; omega, heq⟩)

private lemma nodup_getD_inj : ∀ (L : List ℕ), L.Nodup →
    ∀ i < L.length, ∀ j < L.length, L.getD i 0 = L.getD j 0 → i = j
  | [], _, _, hi, _, _, _ => by simp at hi
  | x :: xs, hnd, i, hi, j, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem : x ∈ xs := heq ▸ getD_mem_of_lt xs j (by simp at hj; omega)
        exact False.elim (hnd.1 hmem)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem : x ∈ xs := heq.symm ▸ getD_mem_of_lt xs i (by simp at hi; omega)
        exact False.elim (hnd.1 hmem)
      | succ j =>
        simp only [List.getD_cons_succ] at heq
        have := nodup_getD_inj xs hnd.2 i (by simp at hi; omega) j (by simp at hj; omega) heq
        omega

private def listStart (L : List ℕ) (i : ℕ) : ℕ :=
  (Finset.range i).sum fun j => (digits (L.getD j 0)).length

private def listTarget (L : List ℕ) (i : ℕ) : ℕ :=
  listStart L (i + 1) + L.getD i 0 - 1

private lemma listStart_succ (L : List ℕ) (i : ℕ) :
    listStart L (i + 1) = listStart L i + (digits (L.getD i 0)).length :=
  Finset.sum_range_succ _ i

private lemma listStart_mono (L : List ℕ) : Monotone (listStart L) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma listStart_append_eq (L M : List ℕ) (i : ℕ) (hi : i ≤ L.length) :
    listStart (L ++ M) i = listStart L i := by
  unfold listStart
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j < L.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  rw [getD_append_left L M j hjl]

private lemma listTarget_append_eq (L M : List ℕ) (i : ℕ) (hi : i < L.length) :
    listTarget (L ++ M) i = listTarget L i := by
  unfold listTarget
  rw [listStart_append_eq L M (i + 1) (by omega), getD_append_left L M i hi]

private lemma listStart_eq_startOf {a : ℕ → ℕ} {L : List ℕ} {n : ℕ}
    (h : ∀ j < n, a j = L.getD j 0) (i : ℕ) (hi : i ≤ n) :
    startOf a i = listStart L i := by
  unfold startOf listStart
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)]

private def ValidPrefix (L : List ℕ) : Prop :=
  L.Nodup ∧
  (∀ x ∈ L, 0 < x) ∧
  (∀ i < L.length, ∀ r < L.length, ∀ j : Fin (digits (L.getD r 0)).length,
    listStart L r + j.val = listTarget L i →
    ((digits (L.getD r 0)).get j) % 2 = (L.getD i 0) % 2) ∧
  (∀ i < L.length, ∀ i' < L.length,
    listTarget L i = listTarget L i' → (L.getD i 0) % 2 = (L.getD i' 0) % 2)

private lemma validPrefix_nil : ValidPrefix [] := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> simp

private lemma allowed_imp_validPrefix {b : ℕ → ℕ} (hb : Allowed b) (n : ℕ) :
    ValidPrefix ((List.range n).map b) := by
  rcases hb with ⟨hinj, hpos, hdig⟩
  let L := (List.range n).map b
  have hlen : L.length = n := by simp [L]
  have hget : ∀ i < n, L.getD i 0 = b i := by
    intro i hi
    simp only [L, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  have hstart : ∀ i ≤ n, listStart L i = startOf b i := by
    intro i hi
    exact (listStart_eq_startOf (fun j hj => (hget j hj).symm) i hi).symm
  have htarg : ∀ i < n, listTarget L i = startOf b (i + 1) + b i - 1 := by
    intro i hi
    unfold listTarget
    rw [hstart (i + 1) (by omega), hget i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.nodup_range.map hinj
  · intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hpos i
  · intro i hi r hr j heq
    rw [hlen] at hi hr
    rw [hstart r (by omega), htarg i hi] at heq
    obtain ⟨d, hdAt, hdpar⟩ := hdig i
    have hgetr : L.getD r 0 = b r := hget r hr
    have hdg : digits (L.getD r 0) = digits (b r) := congrArg digits hgetr
    have hdAt2 : DigitAt b (startOf b (i + 1) + b i - 1) ((digits (L.getD r 0)).get j) :=
      ⟨r, ⟨j.val, hdg ▸ j.isLt⟩, heq, (list_get_congr hdg j).symm⟩
    have hdeq : d = (digits (L.getD r 0)).get j := digitAt_unique hdAt hdAt2
    rw [← hdeq, hdpar, hget i hi]
  · intro i hi i' hi' heq
    rw [hlen] at hi hi'
    rw [htarg i hi, htarg i' hi'] at heq
    obtain ⟨d1, hd1, hp1⟩ := hdig i
    obtain ⟨d2, hd2, hp2⟩ := hdig i'
    rw [heq] at hd1
    have hdeq : d1 = d2 := digitAt_unique hd1 hd2
    rw [hget i hi, hget i' hi', ← hp1, hdeq, hp2]

private def repTwo (len : ℕ) : ℕ :=
  fromDigits (List.replicate len 2)

private lemma digits_repTwo (len : ℕ) : digits (repTwo len) = List.replicate len 2 := by
  apply digits_fromDigits
  intro d hd
  have := List.eq_of_mem_replicate hd
  omega

private lemma repTwo_pos {len : ℕ} (hlen : 0 < len) : 0 < repTwo len := by
  apply fromDigits_pos
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro d hd
    have := List.eq_of_mem_replicate hd
    omega

private lemma repTwo_mod_two {len : ℕ} (hlen : 0 < len) : repTwo len % 2 = 0 := by
  have hne : List.replicate len 2 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [repTwo, fromDigits_mod_two _ hne]
  have hmem : (List.replicate len 2).getLast hne ∈ List.replicate len 2 := List.getLast_mem hne
  have heq := List.eq_of_mem_replicate hmem
  omega

private lemma validPrefix_extend_allowed {L : List ℕ} (hV : ValidPrefix L) :
    ∃ b : ℕ → ℕ, Allowed b ∧ ∀ i < L.length, b i = L.getD i 0 := by
  classical
  rcases hV with ⟨hnd, hposL, hpast, hcons⟩
  let n := L.length
  let S := listStart L n
  let M := (Finset.range n).sup fun i => listTarget L i + 1
  let Dmax := (Finset.range n).sup fun i => (digits (L.getD i 0)).length
  let R := M + Dmax + 2
  have hRge : 2 ≤ R := by omega
  let dFun : Fin R → ℕ := fun p =>
    if p.val + 1 < R ∧ ∃ i < n, listTarget L i = S + p.val ∧ L.getD i 0 % 2 = 1
    then 1 else 2
  let ds : List ℕ := List.ofFn dFun
  have hds_len : ds.length = R := List.length_ofFn
  have hds_ne : ds ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hds_len] at this
    simp at this
  have hds_valid : ∀ d ∈ ds, 1 ≤ d ∧ d < 10 := by
    intro d hd
    simp only [ds, List.mem_ofFn] at hd
    rcases hd with ⟨p, rfl⟩
    dsimp only [dFun]
    split_ifs <;> omega
  let pad := fromDigits ds
  have hdigits_pad : digits pad = ds := digits_fromDigits ds hds_valid
  have hpad_len : (digits pad).length = R := by rw [hdigits_pad, hds_len]
  have hpad_pos : 0 < pad := fromDigits_pos ds hds_ne hds_valid
  have hpad_even : pad % 2 = 0 := by
    rw [fromDigits_mod_two ds hds_ne]
    have hlast_idx : ds.getLast hds_ne = ds[R - 1]'(by rw [hds_len]; omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [hlast_idx]
    have hget_fn : ds[R - 1]'(by rw [hds_len]; omega) = dFun ⟨R - 1, by omega⟩ := by
      simp only [ds, List.getElem_ofFn]
    rw [hget_fn]
    dsimp only [dFun]
    rw [if_neg (by intro h; omega)]
  let b : ℕ → ℕ := fun i =>
    if i < n then L.getD i 0
    else if i = n then pad
    else repTwo (R + (i - n))
  have hb_pref : ∀ i < n, b i = L.getD i 0 := fun i hi => if_pos hi
  have hb_n : b n = pad := by simp [b]
  have hb_gt : ∀ i, n < i → b i = repTwo (R + (i - n)) := by
    intro i hi
    simp only [b, if_neg (by omega : ¬ i < n), if_neg (by omega : i ≠ n)]
  have hb_pos : ∀ i, 0 < b i := by
    intro i
    by_cases h1 : i < n
    · rw [hb_pref i h1]
      exact hposL _ (getD_mem_of_lt L i h1)
    · by_cases h2 : i = n
      · subst h2; rw [hb_n]; exact hpad_pos
      · rw [hb_gt i (by omega)]
        exact repTwo_pos (by omega)
  have hb_len_lt : ∀ i < n, (digits (b i)).length ≤ Dmax := by
    intro i hi
    rw [hb_pref i hi]
    exact Finset.le_sup (f := fun j => (digits (L.getD j 0)).length) (Finset.mem_range.mpr hi)
  have hb_len_gt : ∀ i, n < i → (digits (b i)).length = R + (i - n) := by
    intro i hi
    rw [hb_gt i hi, digits_repTwo, List.length_replicate]
  have hb_inj : Function.Injective b := by
    intro i1 i2 heq
    by_contra hne
    have hlt_case : ∀ u v, u < v → b u = b v → False := by
      intro u v huv hbuv
      by_cases hv : v < n
      · have hu : u < n := lt_trans huv hv
        rw [hb_pref u hu, hb_pref v hv] at hbuv
        exact absurd (nodup_getD_inj L hnd u hu v hv hbuv) (by omega)
      · by_cases hvn : v = n
        · subst hvn
          have h1 := hb_len_lt u huv
          have h2 : (digits (b n)).length = R := by rw [hb_n, hpad_len]
          have hlen_eq := congrArg (fun x => (digits x).length) hbuv
          omega
        · have hvgt : n < v := by omega
          have hvlen := hb_len_gt v hvgt
          have hlen_eq := congrArg (fun x => (digits x).length) hbuv
          by_cases hu : u < n
          · have h1 := hb_len_lt u hu
            omega
          · by_cases hun : u = n
            · subst hun
              have h1 : (digits (b n)).length = R := by rw [hb_n, hpad_len]
              omega
            · have hugt : n < u := by omega
              have hulen := hb_len_gt u hugt
              omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_case i1 i2 h heq
    · exact hlt_case i2 i1 h heq.symm
  have hstart_le : ∀ i ≤ n, startOf b i = listStart L i :=
    listStart_eq_startOf hb_pref
  have hstart_n1 : startOf b (n + 1) = S + R := by
    rw [startOf_succ, hstart_le n le_rfl, hb_n, hpad_len]
  have hdig_cond : ∀ i, ∃ d, DigitAt b (startOf b (i + 1) + b i - 1) d ∧ d % 2 = b i % 2 := by
    intro i
    let k := startOf b (i + 1) + b i - 1
    obtain ⟨r, j, hk⟩ := exists_digitAt hb_pos k
    refine ⟨(digits (b r)).get j, ⟨r, j, hk, rfl⟩, ?_⟩
    by_cases hi : i < n
    · have hk_eq : k = listTarget L i := by
        dsimp only [k, listTarget]
        rw [hstart_le (i + 1) (by omega), hb_pref i hi]
      have hk_ltM : k < M := by
        have hle : listTarget L i + 1 ≤ M :=
          Finset.le_sup (f := fun t => listTarget L t + 1) (Finset.mem_range.mpr hi)
        omega
      have hr_le : r ≤ n := by
        by_contra hgt
        have h1 : startOf b (n + 1) ≤ startOf b r := startOf_mono b (by omega)
        rw [hstart_n1] at h1
        omega
      by_cases hr : r < n
      · have hbr := hb_pref r hr
        have hbi := hb_pref i hi
        have heq_r : listStart L r + j.val = listTarget L i := by
          rw [← hstart_le r (by omega), ← hk_eq]
          exact hk
        have hres := hpast i hi r hr ⟨j.val, by rw [← hbr]; exact j.isLt⟩ heq_r
        rw [hbi]
        simpa [hbr] using hres
      · have hrn : r = n := by omega
        subst hrn
        have hSj : S + j.val = listTarget L i := by
          dsimp only [S]
          rw [← hstart_le n le_rfl, ← hk_eq]
          exact hk
        have hj_lt_R : j.val + 1 < R := by omega
        have hdig_val : (digits (b n)).get j = dFun ⟨j.val, by omega⟩ := by
          have hbn : digits (b n) = ds := by rw [hb_n, hdigits_pad]
          rw [list_get_congr hbn j]
          simp only [ds, List.get_eq_getElem, List.getElem_ofFn]
        rw [hdig_val, hb_pref i hi]
        dsimp only [dFun]
        by_cases hpar : L.getD i 0 % 2 = 1
        · rw [if_pos ⟨hj_lt_R, i, hi, hSj.symm, hpar⟩]
          omega
        · have hpar0 : L.getD i 0 % 2 = 0 := by omega
          have hno : ¬ (j.val + 1 < R ∧ ∃ t < n, listTarget L t = S + j.val ∧ L.getD t 0 % 2 = 1) := by
            rintro ⟨_, t, ht, hSt, ht1⟩
            have hteq : listTarget L t = listTarget L i := by omega
            have hpeq := hcons t ht i hi hteq
            omega
          rw [if_neg hno]
          omega
    · have hbi_even : b i % 2 = 0 := by
        by_cases hin : i = n
        · subst hin; rw [hb_n]; exact hpad_even
        · rw [hb_gt i (by omega)]
          exact repTwo_mod_two (by omega)
      have hk_ge : startOf b (n + 1) ≤ k := by
        have h1 : startOf b (n + 1) ≤ startOf b (i + 1) := startOf_mono b (by omega)
        have h2 : 1 ≤ b i := hb_pos i
        dsimp only [k]
        omega
      have hr_gt : n < r := by
        by_contra hle
        have h1 : startOf b (r + 1) ≤ startOf b (n + 1) := startOf_mono b (by omega)
        rw [startOf_succ] at h1
        have hjlt := j.isLt
        omega
      have hbr : digits (b r) = List.replicate (R + (r - n)) 2 := by
        rw [hb_gt r hr_gt, digits_repTwo]
      have hmem : (digits (b r)).get j ∈ List.replicate (R + (r - n)) 2 := by
        rw [← hbr]
        exact List.get_mem _ _
      have heq2 := List.eq_of_mem_replicate hmem
      rw [heq2, hbi_even]
  exact ⟨b, ⟨hb_inj, hb_pos, hdig_cond⟩, hb_pref⟩

private lemma validPrefix_snoc_of_conds {L : List ℕ} (hV : ValidPrefix L) {x : ℕ}
    (hxpos : 0 < x) (hxnot : x ∉ L)
    (hpast_x : ∀ i < L.length, ∀ j : Fin (digits x).length,
      listStart L L.length + j.val = listTarget L i →
      ((digits x).get j) % 2 = (L.getD i 0) % 2)
    (hcons_x : ∀ i < L.length,
      listTarget L i = listStart L L.length + (digits x).length + x - 1 →
      (L.getD i 0) % 2 = x % 2) :
    ValidPrefix (L ++ [x]) := by
  rcases hV with ⟨hnd, hposL, hpast, hcons⟩
  let n := L.length
  let Lx := L ++ [x]
  have hlen : Lx.length = n + 1 := by simp [Lx, n]
  have hget_lt : ∀ i < n, Lx.getD i 0 = L.getD i 0 := fun i hi => getD_append_left L [x] i hi
  have hget_n : Lx.getD n 0 = x := getD_append_right L x
  have hstart_le : ∀ i ≤ n, listStart Lx i = listStart L i :=
    fun i hi => listStart_append_eq L [x] i hi
  have hstart_n1 : listStart Lx (n + 1) = listStart L n + (digits x).length := by
    rw [listStart_succ, hstart_le n le_rfl, hget_n]
  have htarg_lt : ∀ i < n, listTarget Lx i = listTarget L i :=
    fun i hi => listTarget_append_eq L [x] i hi
  have htarg_n : listTarget Lx n = listStart L n + (digits x).length + x - 1 := by
    unfold listTarget
    rw [hstart_n1, hget_n]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, ?_⟩
    intro y hy z hz
    simp only [List.mem_singleton] at hz
    subst hz
    intro heq
    subst heq
    exact hxnot hy
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hposL y h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hxpos
  · intro i hi r hr j heq
    rw [hlen] at hi hr
    by_cases hin : i = n
    · subst hin
      rw [htarg_n] at heq
      have h1 : listStart Lx (r + 1) ≤ listStart Lx (n + 1) := listStart_mono Lx (by omega)
      rw [listStart_succ, hstart_n1] at h1
      dsimp only [Lx] at h1
      have hjlt := j.isLt
      omega
    · have hilt : i < n := by omega
      rw [htarg_lt i hilt] at heq
      rw [hget_lt i hilt]
      by_cases hrn : r = n
      · subst hrn
        rw [hstart_le n le_rfl] at heq
        have hdg : digits (Lx.getD n 0) = digits x := congrArg digits hget_n
        rw [list_get_congr hdg j]
        exact hpast_x i hilt ⟨j.val, hdg ▸ j.isLt⟩ heq
      · have hrlt : r < n := by omega
        rw [hstart_le r (by omega)] at heq
        have hdg : digits (Lx.getD r 0) = digits (L.getD r 0) := congrArg digits (hget_lt r hrlt)
        rw [list_get_congr hdg j]
        exact hpast i hilt r hrlt ⟨j.val, hdg ▸ j.isLt⟩ heq
  · intro i hi i' hi' heq
    rw [hlen] at hi hi'
    by_cases hin : i = n
    · subst hin
      by_cases hi'n : i' = n
      · subst hi'n; rfl
      · have hi'lt : i' < n := by omega
        rw [htarg_n, htarg_lt i' hi'lt] at heq
        rw [hget_n, hget_lt i' hi'lt]
        exact (hcons_x i' hi'lt heq.symm).symm
    · have hilt : i < n := by omega
      by_cases hi'n : i' = n
      · subst hi'n
        rw [htarg_lt i hilt, htarg_n] at heq
        rw [hget_lt i hilt, hget_n]
        exact hcons_x i hilt heq
      · have hi'lt : i' < n := by omega
        rw [htarg_lt i hilt, htarg_lt i' hi'lt] at heq
        rw [hget_lt i hilt, hget_lt i' hi'lt]
        exact hcons i hilt i' hi'lt heq

private noncomputable def pref : ℕ → List ℕ
  | 0 => []
  | n + 1 => pref n ++ [sInf {x : ℕ | ValidPrefix (pref n ++ [x])}]

private noncomputable def aSeq (n : ℕ) : ℕ :=
  sInf {x : ℕ | ValidPrefix (pref n ++ [x])}

private lemma pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [aSeq n] := rfl

private lemma pref_length (n : ℕ) : (pref n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref_succ, ih]

private lemma pref_getD (n i : ℕ) (hi : i < n) : (pref n).getD i 0 = aSeq i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pref_succ]
    by_cases hlt : i < n
    · rw [getD_append_left (pref n) [aSeq n] i (by rw [pref_length]; exact hlt)]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      have hlen : (pref i).length = i := pref_length i
      exact (congrArg (fun k => (pref i ++ [aSeq i]).getD k 0) hlen.symm).trans
        (getD_append_right (pref i) (aSeq i))

private lemma pref_eq_map_range (n : ℕ) : pref n = (List.range n).map aSeq := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref_succ, ih, List.range_succ, List.map_append, List.map_singleton]

private lemma pref_valid (n : ℕ) : ValidPrefix (pref n) := by
  induction n with
  | zero => exact validPrefix_nil
  | succ n ih =>
    rw [pref_succ]
    have hne : {x : ℕ | ValidPrefix (pref n ++ [x])}.Nonempty := by
      obtain ⟨b, hb, hpref⟩ := validPrefix_extend_allowed ih
      refine ⟨b n, ?_⟩
      change ValidPrefix (pref n ++ [b n])
      have hVn1 := allowed_imp_validPrefix hb (n + 1)
      have heq : (List.range (n + 1)).map b = pref n ++ [b n] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 1
        apply List.ext_getElem
        · simp [pref_length]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          have hi : i < (pref n).length := h2
          rw [hpref i hi]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [← heq]
      exact hVn1
    exact Nat.sInf_mem hne

private lemma aSeq_le_of_valid (n x : ℕ) (h : ValidPrefix (pref n ++ [x])) : aSeq n ≤ x :=
  Nat.sInf_le h

private lemma aSeq_pos (i : ℕ) : 0 < aSeq i := by
  have hV := pref_valid (i + 1)
  have hmem : aSeq i ∈ pref (i + 1) := by
    rw [pref_succ]
    simp
  exact hV.2.1 _ hmem

private lemma aSeq_inj : Function.Injective aSeq := by
  intro i j heq
  let N := max i j + 1
  have hnd := (pref_valid N).1
  have hi : i < (pref N).length := by rw [pref_length]; omega
  have hj : j < (pref N).length := by rw [pref_length]; omega
  have hget : (pref N).getD i 0 = (pref N).getD j 0 := by
    rw [pref_getD N i (by omega), pref_getD N j (by omega)]
    exact heq
  exact nodup_getD_inj (pref N) hnd i hi j hj hget

private lemma listStart_pref (n i : ℕ) (hi : i ≤ n) :
    listStart (pref n) i = startOf aSeq i :=
  (listStart_eq_startOf (fun j hj => (pref_getD n j hj).symm) i hi).symm

private lemma listTarget_pref (n i : ℕ) (hi : i < n) :
    listTarget (pref n) i = startOf aSeq (i + 1) + aSeq i - 1 := by
  unfold listTarget
  rw [listStart_pref n (i + 1) (by omega), pref_getD n i hi]

private lemma aSeq_allowed : Allowed aSeq := by
  refine ⟨aSeq_inj, aSeq_pos, ?_⟩
  intro i
  let k := startOf aSeq (i + 1) + aSeq i - 1
  obtain ⟨r, j, hk⟩ := exists_digitAt aSeq_pos k
  refine ⟨(digits (aSeq r)).get j, ⟨r, j, hk, rfl⟩, ?_⟩
  let N := max i r + 1
  have hV := pref_valid N
  have hiN : i < (pref N).length := by rw [pref_length]; omega
  have hrN : r < (pref N).length := by rw [pref_length]; omega
  have hgetr : (pref N).getD r 0 = aSeq r := pref_getD N r (by omega)
  have hgeti : (pref N).getD i 0 = aSeq i := pref_getD N i (by omega)
  have heq : listStart (pref N) r + j.val = listTarget (pref N) i := by
    rw [listStart_pref N r (by omega), listTarget_pref N i (by omega)]
    exact hk
  have hdg : digits (aSeq r) = digits ((pref N).getD r 0) := congrArg digits hgetr.symm
  rw [list_get_congr hdg j, ← hgeti]
  exact hV.2.2.1 i hiN r hrN ⟨j.val, hdg ▸ j.isLt⟩ heq

private lemma aSeq_lex_least (b : ℕ → ℕ) (hb : Allowed b) :
    aSeq = b ∨ Earlier aSeq b := by
  by_cases heq : aSeq = b
  · exact Or.inl heq
  · right
    have hne : ∃ i, aSeq i ≠ b i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    classical
    let i := Nat.find hne
    have hdiff : aSeq i ≠ b i := Nat.find_spec hne
    have hlt_eq : ∀ j < i, aSeq j = b j := by
      intro j hj
      by_contra h
      exact Nat.find_min hne hj h
    have hVbi : ValidPrefix (pref i ++ [b i]) := by
      have hVi1 := allowed_imp_validPrefix hb (i + 1)
      have hlist : (List.range (i + 1)).map b = pref i ++ [b i] := by
        rw [List.range_succ, List.map_append, List.map_singleton, pref_eq_map_range]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        exact (hlt_eq j (List.mem_range.mp hj)).symm
      rw [← hlist]
      exact hVi1
    have hle : aSeq i ≤ b i := aSeq_le_of_valid i (b i) hVbi
    exact ⟨i, hlt_eq, by omega⟩

private lemma aSeq_digits_le (n k : ℕ) (hkpos : 0 < k) (hk : 2 * n < 2 ^ k) :
    (digits (aSeq n)).length ≤ k := by
  classical
  have hV := pref_valid n
  have hlen : (pref n).length = n := pref_length n
  let S := listStart (pref n) n
  let reqOdd : Fin k → Prop := fun p =>
    ∃ i < n, listTarget (pref n) i = S + p.val ∧ (pref n).getD i 0 % 2 = 1
  let digitOf : (Fin k → Bool) → Fin k → ℕ := fun f p =>
    if reqOdd p then (if f p then 1 else 3) else (if f p then 2 else 4)
  let dsOf : (Fin k → Bool) → List ℕ := fun f => List.ofFn (digitOf f)
  let numOf : (Fin k → Bool) → ℕ := fun f => fromDigits (dsOf f)
  have hds_valid : ∀ f, ∀ d ∈ dsOf f, 1 ≤ d ∧ d < 10 := by
    intro f d hd
    simp only [dsOf, List.mem_ofFn] at hd
    rcases hd with ⟨p, rfl⟩
    dsimp only [digitOf]
    split_ifs <;> omega
  have hdigits_num : ∀ f, digits (numOf f) = dsOf f := fun f =>
    digits_fromDigits (dsOf f) (hds_valid f)
  have hnum_len : ∀ f, (digits (numOf f)).length = k := fun f => by
    rw [hdigits_num f]
    exact List.length_ofFn
  have hnum_pos : ∀ f, 0 < numOf f := fun f => by
    apply fromDigits_pos (dsOf f) _ (hds_valid f)
    intro h
    have := congrArg List.length h
    simp [dsOf] at this
    omega
  have hnum_lt : ∀ f, numOf f < 10 ^ k := fun f => by
    have h := fromDigits_lt_pow (dsOf f) (hds_valid f)
    simpa [dsOf] using h
  have hnum_inj : Function.Injective numOf := by
    intro f1 f2 h
    have hd : dsOf f1 = dsOf f2 := by rw [← hdigits_num f1, ← hdigits_num f2, h]
    funext p
    have hget : (dsOf f1)[p.val]'(by simp [dsOf]) = (dsOf f2)[p.val]'(by simp [dsOf]) := by
      congr 1
    simp only [dsOf, List.getElem_ofFn] at hget
    dsimp only [digitOf] at hget
    by_cases hr : reqOdd p
    · rw [if_pos hr, if_pos hr] at hget
      cases hf1 : f1 p <;> cases hf2 : f2 p <;> simp [hf1, hf2] at hget ⊢
    · rw [if_neg hr, if_neg hr] at hget
      cases hf1 : f1 p <;> cases hf2 : f2 p <;> simp [hf1, hf2] at hget ⊢
  let bad1 : Finset (Fin k → Bool) := Finset.univ.filter fun f => numOf f ∈ pref n
  let bad2 : Finset (Fin k → Bool) :=
    Finset.univ.filter fun f => ∃ i < n, listTarget (pref n) i = S + k + numOf f - 1
  have hbad1_card : bad1.card ≤ n := by
    have hcard_le : bad1.card ≤ (pref n).toFinset.card := by
      refine Finset.card_le_card_of_injOn numOf ?_ ?_
      · intro f hf
        simp only [bad1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hf)
      · intro f1 _ f2 _ h
        exact hnum_inj h
    have htofin : (pref n).toFinset.card ≤ n := by
      have h1 := List.toFinset_card_le (pref n)
      omega
    exact le_trans hcard_le htofin
  have hbad2_card : bad2.card ≤ n := by
    let targetSet : Finset ℕ := (Finset.range n).image (listTarget (pref n))
    have hcard_le : bad2.card ≤ targetSet.card := by
      refine Finset.card_le_card_of_injOn (fun f => S + k + numOf f - 1) ?_ ?_
      · intro f hf
        simp only [bad2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨i, hi, heq⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩)
      · intro f1 _ f2 _ h
        dsimp only at h
        have hp1 := hnum_pos f1
        have hp2 := hnum_pos f2
        have heq : numOf f1 = numOf f2 := by omega
        exact hnum_inj heq
    exact le_trans hcard_le (by simpa using Finset.card_image_le (f := listTarget (pref n)) (s := Finset.range n))
  have hunion_lt : (bad1 ∪ bad2).card < (Finset.univ : Finset (Fin k → Bool)).card := by
    have h1 : (bad1 ∪ bad2).card ≤ bad1.card + bad2.card := Finset.card_union_le bad1 bad2
    have h2 : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_bool, Fintype.card_fin]
    omega
  have hex_good : ∃ f : Fin k → Bool, f ∉ bad1 ∪ bad2 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin k → Bool)) ⊆ bad1 ∪ bad2 :=
      fun f _ => hall f
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨f, hfgood⟩ := hex_good
  have hnot1 : numOf f ∉ pref n := by
    intro hmem
    exact hfgood (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  have hnot2 : ∀ i < n, listTarget (pref n) i ≠ S + k + numOf f - 1 := by
    intro i hi heq
    exact hfgood (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, heq⟩))
  have hVsnoc : ValidPrefix (pref n ++ [numOf f]) := by
    refine validPrefix_snoc_of_conds hV (hnum_pos f) hnot1 ?_ ?_
    · intro i hi j heq
      rw [hlen] at hi heq
      have hjlt : j.val < k := by rw [← hnum_len f]; exact j.isLt
      have hgetd : (digits (numOf f)).get j = digitOf f ⟨j.val, hjlt⟩ := by
        rw [list_get_congr (hdigits_num f) j]
        simp only [dsOf, List.get_eq_getElem, List.getElem_ofFn]
      rw [hgetd]
      dsimp only [digitOf]
      by_cases hpar : (pref n).getD i 0 % 2 = 1
      · have hreq : reqOdd ⟨j.val, hjlt⟩ := ⟨i, hi, heq.symm, hpar⟩
        rw [if_pos hreq]
        cases f ⟨j.val, hjlt⟩
        · change 3 % 2 = _; omega
        · change 1 % 2 = _; omega
      · have hno : ¬ reqOdd ⟨j.val, hjlt⟩ := by
          rintro ⟨t, ht, hSt, ht1⟩
          dsimp only [S] at hSt
          have hteq : listTarget (pref n) t = listTarget (pref n) i := by omega
          have hpeq := hV.2.2.2 t (by rw [hlen]; exact ht) i (by rw [hlen]; exact hi) hteq
          omega
        rw [if_neg hno]
        cases f ⟨j.val, hjlt⟩
        · change 4 % 2 = _; omega
        · change 2 % 2 = _; omega
    · intro i hi heq
      rw [hlen] at hi heq
      rw [hnum_len f] at heq
      exact False.elim (hnot2 i hi heq)
  have hle : aSeq n ≤ numOf f := aSeq_le_of_valid n (numOf f) hVsnoc
  exact digits_length_le_of_lt (lt_of_le_of_lt hle (hnum_lt f))

private lemma sq_lt_two_pow : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m < 5
    · have hm5 : m + 1 = 5 := by omega
      rw [hm5]
      norm_num
    · have hih := ih (by omega)
      have hstep : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 < 2 * m ^ 2 := hstep
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

private lemma exists_r_large (K : ℕ) (hK : 1 ≤ K) :
    ∃ r : ℕ, 1 ≤ r ∧ K * (K * r + 2) ≤ 2 ^ (r - 1) := by
  let r := 2 * K ^ 2 + 10
  refine ⟨r, by omega, ?_⟩
  have hsq : (r - 1) ^ 2 < 2 ^ (r - 1) := sq_lt_two_pow (r - 1) (by omega)
  have hpoly : K * (K * r + 2) ≤ (r - 1) ^ 2 := by
    have hr1 : r - 1 = 2 * K ^ 2 + 9 := by omega
    rw [hr1]
    dsimp only [r]
    nlinarith
  omega

private lemma exists_clean_block (K r : ℕ) :
    ∃ q < K * r + 2, ∀ i, q * K ≤ i → i < (q + 1) * K → K * r < aSeq i := by
  by_contra hall
  push Not at hall
  classical
  have hchoose : ∀ q < K * r + 2, ∃ i, q * K ≤ i ∧ i < (q + 1) * K ∧ aSeq i ≤ K * r := hall
  let f : ℕ → ℕ := fun q => if h : q < K * r + 2 then Classical.choose (hchoose q h) else 0
  have hf_spec : ∀ q (h : q < K * r + 2),
      q * K ≤ f q ∧ f q < (q + 1) * K ∧ aSeq (f q) ≤ K * r := by
    intro q h
    simp only [f, dif_pos h]
    exact Classical.choose_spec (hchoose q h)
  have hcard : (Finset.range (K * r + 2)).card ≤ (Finset.Icc 1 (K * r)).card := by
    refine Finset.card_le_card_of_injOn (fun q => aSeq (f q)) ?_ ?_
    · intro q hq
      have hqlt : q < K * r + 2 := Finset.mem_range.mp hq
      have hs := hf_spec q hqlt
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨aSeq_pos (f q), hs.2.2⟩)
    · intro q1 hq1 q2 hq2 heq
      have hq1lt : q1 < K * r + 2 := Finset.mem_range.mp hq1
      have hq2lt : q2 < K * r + 2 := Finset.mem_range.mp hq2
      have hfeq : f q1 = f q2 := aSeq_inj heq
      have hs1 := hf_spec q1 hq1lt
      have hs2 := hf_spec q2 hq2lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (q1 + 1) * K ≤ q2 * K := Nat.mul_le_mul_right K hlt
        omega
      · have hle : (q2 + 1) * K ≤ q1 * K := Nat.mul_le_mul_right K hgt
        omega
  simp only [Finset.card_range, Nat.card_Icc] at hcard
  omega

private lemma aSeq_surj : ∀ m : ℕ, 0 < m → ∃ i, aSeq i = m := by
  by_contra hnot
  push Not at hnot
  classical
  let m := Nat.find hnot
  have hm_spec : 0 < m ∧ ∀ i, aSeq i ≠ m := Nat.find_spec hnot
  have hm_pos : 0 < m := hm_spec.1
  have hm_miss : ∀ i, aSeq i ≠ m := hm_spec.2
  have hlt_hit : ∀ y, 0 < y → y < m → ∃ i, aSeq i = y := by
    intro y hypos hylt
    by_contra hmiss
    push Not at hmiss
    exact Nat.find_min hnot hylt ⟨hypos, hmiss⟩
  have hex_N0 : ∃ N0 : ℕ, ∀ y, 0 < y → y < m → ∃ i < N0, aSeq i = y := by
    let idxOf : ℕ → ℕ := fun y =>
      if h : 0 < y ∧ y < m then Classical.choose (hlt_hit y h.1 h.2) else 0
    refine ⟨(Finset.range m).sup (fun y => idxOf y + 1), ?_⟩
    intro y hypos hylt
    refine ⟨idxOf y, ?_, ?_⟩
    · have hle : idxOf y + 1 ≤ (Finset.range m).sup (fun t => idxOf t + 1) :=
        Finset.le_sup (f := fun t => idxOf t + 1) (Finset.mem_range.mpr hylt)
      omega
    · have hy : 0 < y ∧ y < m := ⟨hypos, hylt⟩
      simp only [idxOf, dif_pos hy]
      exact Classical.choose_spec (hlt_hit y hy.1 hy.2)
  obtain ⟨N0, hN0⟩ := hex_N0
  let L := (digits m).length
  let B := 10 ^ (L + m)
  have hex_N1 : ∃ N1 : ℕ, N0 ≤ N1 ∧ ∀ j, N1 ≤ j → B ≤ aSeq j := by
    have hfin : {j : ℕ | aSeq j < B}.Finite := by
      have hsub : {j : ℕ | aSeq j < B} ⊆ aSeq ⁻¹' (Finset.range B : Set ℕ) := by
        intro j hj
        exact Finset.mem_range.mpr hj
      exact ((Finset.range B).finite_toSet.preimage aSeq_inj.injOn).subset hsub
    let Ssmall := hfin.toFinset
    refine ⟨max N0 (Ssmall.sup (fun j => j + 1)), le_max_left _ _, ?_⟩
    intro j hj
    by_contra hlt
    have hmem : j ∈ Ssmall := hfin.mem_toFinset.mpr (Nat.lt_of_not_ge hlt)
    have hle : j + 1 ≤ Ssmall.sup (fun t => t + 1) :=
      Finset.le_sup (f := fun t => t + 1) hmem
    have hmax := le_max_right N0 (Ssmall.sup (fun t => t + 1))
    omega
  obtain ⟨N1, hN01, hN1⟩ := hex_N1
  have hblocked : ∀ j, N1 ≤ j →
      ∃ i < j, startOf aSeq j ≤ startOf aSeq (i + 1) + aSeq i - 1 ∧
        startOf aSeq (i + 1) + aSeq i - 1 < startOf aSeq (j + 1) := by
    intro j hj
    have hnotV : ¬ ValidPrefix (pref j ++ [m]) := by
      intro hV
      have hle : aSeq j ≤ m := aSeq_le_of_valid j m hV
      have hlt : aSeq j < m := lt_of_le_of_ne hle (hm_miss j)
      obtain ⟨i, hiN0, heq⟩ := hN0 (aSeq j) (aSeq_pos j) hlt
      have hij : i = j := aSeq_inj heq
      omega
    have hm_not_in : m ∉ pref j := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getD (pref j) m).mp hmem
      rw [pref_length] at hi
      rw [pref_getD j i hi] at heq
      exact hm_miss i heq
    have hVj := pref_valid j
    have hlenj : (pref j).length = j := pref_length j
    have hfail : ¬ ((∀ i < (pref j).length, ∀ p : Fin (digits m).length,
          listStart (pref j) (pref j).length + p.val = listTarget (pref j) i →
          ((digits m).get p) % 2 = ((pref j).getD i 0) % 2) ∧
        (∀ i < (pref j).length,
          listTarget (pref j) i = listStart (pref j) (pref j).length + (digits m).length + m - 1 →
          ((pref j).getD i 0) % 2 = m % 2)) := by
      rintro ⟨h1, h2⟩
      exact hnotV (validPrefix_snoc_of_conds hVj hm_pos hm_not_in h1 h2)
    have hlen_aj : (digits m).length + m < (digits (aSeq j)).length :=
      digits_length_gt_of_pow_le (hN1 j hj)
    have hS_eq : listStart (pref j) (pref j).length = startOf aSeq j := by
      rw [hlenj, listStart_pref j j le_rfl]
    by_cases h1 : ∀ i < (pref j).length, ∀ p : Fin (digits m).length,
        listStart (pref j) (pref j).length + p.val = listTarget (pref j) i →
        ((digits m).get p) % 2 = ((pref j).getD i 0) % 2
    · have h2 : ¬ ∀ i < (pref j).length,
          listTarget (pref j) i = listStart (pref j) (pref j).length + (digits m).length + m - 1 →
          ((pref j).getD i 0) % 2 = m % 2 := fun h => hfail ⟨h1, h⟩
      push Not at h2
      rcases h2 with ⟨i, hi, htarg, _⟩
      rw [hlenj] at hi
      rw [listTarget_pref j i hi, hS_eq] at htarg
      refine ⟨i, hi, by omega, ?_⟩
      rw [startOf_succ aSeq j]
      omega
    · push Not at h1
      rcases h1 with ⟨i, hi, p, heq, _⟩
      rw [hlenj] at hi
      rw [listTarget_pref j i hi, hS_eq] at heq
      have hplt : p.val < (digits m).length := p.isLt
      refine ⟨i, hi, by omega, ?_⟩
      rw [startOf_succ aSeq j]
      omega
  let K := N1 + 1
  obtain ⟨r, hr1, hrpow⟩ := exists_r_large K (by omega)
  obtain ⟨q, hqlt, hclean⟩ := exists_clean_block K r
  let b := (q + 1) * K
  have hb_ge_K : K ≤ b := Nat.le_mul_of_pos_left K (by omega)
  have hb_le_pow : b ≤ 2 ^ (r - 1) := by
    have h1 : (q + 1) * K ≤ (K * r + 2) * K := Nat.mul_le_mul_right K (by omega)
    have h2 : (K * r + 2) * K = K * (K * r + 2) := mul_comm _ _
    omega
  have hlen_le_r : ∀ t < b, (digits (aSeq t)).length ≤ r := by
    intro t ht
    have h2t : 2 * t < 2 ^ r := by
      have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      omega
    exact aSeq_digits_le t r (by omega) h2t
  let P : ℕ → ℕ := fun i => startOf aSeq (i + 1) + aSeq i - 1
  let lowSet : Finset ℕ := (Finset.range b).filter fun i => P i < startOf aSeq b
  let highSet : Finset ℕ := (Finset.range b).filter fun i => startOf aSeq b ≤ P i
  have hlow_card : b - N1 ≤ lowSet.card := by
    let pick : ℕ → ℕ := fun j =>
      if h : N1 ≤ j then Classical.choose (hblocked j h) else 0
    have hpick_spec : ∀ j (h : N1 ≤ j),
        pick j < j ∧ startOf aSeq j ≤ P (pick j) ∧ P (pick j) < startOf aSeq (j + 1) := by
      intro j h
      simp only [pick, dif_pos h]
      exact Classical.choose_spec (hblocked j h)
    have hcard : (Finset.Ico N1 b).card ≤ lowSet.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hjN1, hjb⟩
        have hs := hpick_spec j hjN1
        have hlt_b : P (pick j) < startOf aSeq b :=
          lt_of_lt_of_le hs.2.2 (startOf_mono aSeq (by omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hs.1 hjb), hlt_b⟩
      · intro j1 hj1 j2 hj2 heq
        have hj1N1 : N1 ≤ j1 := (Finset.mem_Ico.mp hj1).1
        have hj2N1 : N1 ≤ j2 := (Finset.mem_Ico.mp hj2).1
        have hs1 := hpick_spec j1 hj1N1
        have hs2 := hpick_spec j2 hj2N1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : startOf aSeq (j1 + 1) ≤ startOf aSeq j2 := startOf_mono aSeq (by omega)
          rw [heq] at hs1
          omega
        · have hle : startOf aSeq (j2 + 1) ≤ startOf aSeq j1 := startOf_mono aSeq (by omega)
          rw [heq] at hs1
          omega
    simpa [Nat.card_Ico] using hcard
  have hhigh_card : K ≤ highSet.card := by
    have hsub : Finset.Ico (q * K) b ⊆ highSet := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
      have hai : K * r < aSeq i := hclean i hi1 hi2
      have hdiff : startOf aSeq b - startOf aSeq (i + 1) ≤ (b - (i + 1)) * r := by
        have hsum_eq : startOf aSeq b =
            startOf aSeq (i + 1) + ∑ t ∈ Finset.Ico (i + 1) b, (digits (aSeq t)).length := by
          unfold startOf
          have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) b) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 := Finset.mem_range.mp hx1
            have h2 := (Finset.mem_Ico.mp hx2).1
            omega
          have hunion : Finset.range (i + 1) ∪ Finset.Ico (i + 1) b = Finset.range b := by
            ext x
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [← hunion, Finset.sum_union hdisj]
        have hbound : ∑ t ∈ Finset.Ico (i + 1) b, (digits (aSeq t)).length ≤
            ∑ _t ∈ Finset.Ico (i + 1) b, r :=
          Finset.sum_le_sum fun t ht => hlen_le_r t (Finset.mem_Ico.mp ht).2
        simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hbound
        omega
      have hbi : b - (i + 1) ≤ K := by
        dsimp only [b]
        have : (q + 1) * K = q * K + K := by ring
        omega
      have hmul : (b - (i + 1)) * r ≤ K * r := Nat.mul_le_mul_right r hbi
      have hPi : startOf aSeq b ≤ P i := by
        dsimp only [P]
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hPi⟩
    have hcard := Finset.card_le_card hsub
    have hico : (Finset.Ico (q * K) b).card = K := by
      simp only [Nat.card_Ico, b]
      have : (q + 1) * K = q * K + K := by ring
      omega
    omega
  have hdisj : Disjoint lowSet highSet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  have hsub_all : lowSet ∪ highSet ⊆ Finset.range b := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have htot := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at htot
  omega

theorem main_proof :
    ∃ a : ℕ → ℕ, Allowed a ∧ (∀ b, Allowed b → a = b ∨ Earlier a b) ∧
      ∀ m : ℕ, 0 < m → ∃ i, a i = m :=
  ⟨aSeq, aSeq_allowed, aSeq_lex_least, aSeq_surj⟩

end OMA.A322466Proof

open OMA.A322466Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a322466.main := main_proof
