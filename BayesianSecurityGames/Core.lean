module

public import BayesianSecurityGames.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace BayesianSecurityGames

namespace Construction

abbrev T (g : GameInput) := Fin g.numTargets
abbrev H (g : GameInput) := Fin g.numTypes

noncomputable section

private theorem clearing {I : Type} [Fintype I] [Nonempty I]
    (F : (I → ℝ) → I → ℝ)
    (cf : ∀ i, Continuous fun x => F x i)
    (mono : ∀ x y : I → ℝ, x ≤ y → ∀ i, x i = y i → F x i ≤ F y i)
    (drop : ∀ x y : I → ℝ, (∃ i, y i < x i) →
      ∃ i, y i < x i ∧ F x i < F y i)
    (k : ℝ) (hk : 0 ≤ k) (hn : k ≤ Fintype.card I) :
    ∃ x ∈ Set.Icc (0 : I → ℝ) 1, (∑ i, x i) = k ∧
      ∀ i j, 0 < x i → x j < 1 → F x j ≤ F x i := by
  classical
  let B := Set.Icc (0 : I → ℝ) 1
  let R (z : ℝ) (x : I → ℝ) :=
    ∀ i, (x i = 1 ∨ F x i ≤ z) ∧ (x i = 0 ∨ z ≤ F x i)
  have h1 : (1 : I → ℝ) ∈ B := ⟨fun _ => zero_le_one, le_rfl⟩
  have h0 : (0 : I → ℝ) ∈ B := ⟨le_rfl, fun _ => zero_le_one⟩
  have ex (z : ℝ) : ∃ x : ↥B, R z x.val := by
    let P : Set (I → ℝ) := {x | ∀ i, x i = 1 ∨ F x i ≤ z}
    have cp : IsClosed P := by
      simp only [P, Set.setOf_forall]
      refine isClosed_iInter fun i => ?_
      have e : IsClosed {x : I → ℝ | x i = 1} :=
        isClosed_eq (continuous_apply i) continuous_const
      exact e.union (isClosed_le (cf i) continuous_const)
    have compact : IsCompact (B ∩ P) := isCompact_Icc.inter_right cp
    obtain ⟨x, ⟨hx, hp⟩, hm⟩ := compact.exists_isMinOn
      ⟨1, h1, fun _ => Or.inl rfl⟩
      (show Continuous (fun x : I → ℝ => ∑ i, x i) by fun_prop).continuousOn
    refine ⟨⟨x, hx⟩, fun i => ⟨hp i, ?_⟩⟩
    change x i = 0 ∨ z ≤ F x i
    by_cases hi : x i = 0
    · exact Or.inl hi
    right
    by_contra hz
    have hi' : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
    let y (r : ℝ) (j : I) := if j = i then r else x j
    have cy : Continuous y := by
      apply continuous_pi
      intro j
      by_cases h : j = i <;> simp [y, h] <;> fun_prop
    have ey : y (x i) = x := by
      funext j
      by_cases h : j = i <;> simp [y, h]
    have ef : F (y (x i)) i < z := by rw [ey]; exact lt_of_not_ge hz
    have ev : ∀ᶠ r in 𝓝 (x i), 0 < r ∧ F (y r) i < z :=
      (eventually_gt_nhds hi').and
        (((cf i).comp cy).continuousAt.eventually (eventually_lt_nhds ef))
    have ev' : ∀ᶠ r in 𝓝[<] (x i), 0 < r ∧ F (y r) i < z :=
      ev.filter_mono nhdsWithin_le_nhds
    obtain ⟨r, ⟨hr, hfr⟩, hri⟩ := (ev'.and
      (show ∀ᶠ r in 𝓝[<] (x i), r < x i from self_mem_nhdsWithin)).exists
    have hy : y r ≤ x := by
      intro j
      by_cases h : j = i
      · simpa [y, h] using hri.le
      · simp [y, h]
    have hyB : y r ∈ B := by
      refine ⟨?_, hy.trans hx.2⟩
      intro j
      by_cases h : j = i
      · simpa [y, h] using hr.le
      · simpa [y, h] using hx.1 j
    have hyP : y r ∈ P := by
      intro j
      by_cases h : j = i
      · subst j; exact Or.inr hfr.le
      have eq : y r j = x j := by simp [y, h]
      rcases hp j with hj | hj
      · exact Or.inl (eq.trans hj)
      · exact Or.inr ((mono _ _ hy j eq).trans hj)
    have hs : ∑ j, y r j < ∑ j, x j :=
      Finset.sum_lt_sum (fun j _ => hy j)
        ⟨i, Finset.mem_univ _, by simpa [y] using hri⟩
    exact hs.not_ge (hm (show y r ∈ B ∩ P from ⟨hyB, hyP⟩))
  have unique (z : ℝ) (x y : ↥B) (hx : R z x.val) (hy : R z y.val) :
      x ≤ y := by
    change x.val ≤ y.val
    intro i
    by_contra h
    obtain ⟨j, hj, hf⟩ := drop x.val y.val ⟨i, lt_of_not_ge h⟩
    have hxj : 0 < x.val j := lt_of_le_of_lt (y.property.1 j) hj
    have hyj : y.val j < 1 := lt_of_lt_of_le hj (x.property.2 j)
    have a := (hx j).2.resolve_left hxj.ne'
    have b := (hy j).1.resolve_left hyj.ne
    exact hf.not_ge (b.trans a)
  choose f hf using ex
  have eqf (z : ℝ) (x : ↥B) (h : R z x.val) : f z = x :=
    le_antisymm (unique z _ _ (hf z) h) (unique z _ _ h (hf z))
  letI : CompactSpace ↥B :=
    isCompact_iff_compactSpace.mp (show IsCompact B from isCompact_Icc)
  have cf' : Continuous f := by
    rw [continuous_iff_isClosed]
    intro s hs
    have eq : f ⁻¹' s =
        Prod.fst '' {p : ℝ × ↥B | R p.1 p.2.val ∧ p.2 ∈ s} := by
      ext z
      constructor
      · intro h; exact ⟨(z, f z), ⟨hf z, h⟩, rfl⟩
      · rintro ⟨⟨w, x⟩, ⟨h, hxs⟩, rfl⟩
        change f w ∈ s
        rw [eqf w x h]
        exact hxs
    have cr : IsClosed {p : ℝ × ↥B | R p.1 p.2.val} := by
      simp only [R, Set.setOf_forall]
      refine isClosed_iInter fun i => ?_
      have cx : Continuous (fun p : ℝ × ↥B => p.2.val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      have cg : Continuous (fun p : ℝ × ↥B => F p.2.val i) :=
        (cf i).comp (continuous_subtype_val.comp continuous_snd)
      have c1 : IsClosed {p : ℝ × ↥B | p.2.val i = 1} :=
        isClosed_eq cx continuous_const
      have c0 : IsClosed {p : ℝ × ↥B | p.2.val i = 0} :=
        isClosed_eq cx continuous_const
      exact (c1.union (isClosed_le cg continuous_fst)).inter
        (c0.union (isClosed_le continuous_fst cg))
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (cr.inter (hs.preimage continuous_snd))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (F 1)
    Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (F 0)
    Finset.univ_nonempty
  let l := min (F 1 i) (F 0 j)
  let r := max (F 1 i) (F 0 j)
  have hfl : f l = ⟨1, h1⟩ := by
    apply eqf
    intro t
    exact ⟨Or.inl rfl, Or.inr ((min_le_left _ _).trans (hi t (Finset.mem_univ _)))⟩
  have hfr : f r = ⟨0, h0⟩ := by
    apply eqf
    intro t
    exact ⟨Or.inr ((hj t (Finset.mem_univ _)).trans (le_max_right _ _)), Or.inl rfl⟩
  let S (z : ℝ) := ∑ i, (f z).val i
  have cs : Continuous S := by unfold S; fun_prop
  have hs : k ∈ Set.Icc (S r) (S l) := by
    simpa [S, hfl, hfr] using And.intro hk hn
  have hlr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hlr cs.continuousOn hs
  refine ⟨(f z).val, (f z).property, hz, ?_⟩
  intro t s ht hs'
  exact ((hf z s).1.resolve_left hs'.ne).trans ((hf z t).2.resolve_left ht.ne')

def U (g : GameInput) (x : T g → ℝ) (θ : H g) (i : T g) : ℝ :=
  (1 - x i) * (g.attackerPayoff θ i).1 + x i * (g.attackerPayoff θ i).2

def M (g : GameInput) (a : H g → T g → ℝ) (i : T g) : ℝ :=
  ∑ θ, (g.prior θ : ℝ) * a θ i

def G (g : GameInput) (a : H g → T g → ℝ) (i : T g) : ℝ :=
  M g a i * ((g.defenderPayoff i).2 - (g.defenderPayoff i).1 : ℝ)

private theorem smooth (g : GameInput) (hg : g.Valid) (e : ℝ) (he : 0 < e) :
    ∃ (x : T g → ℝ) (a : H g → T g → ℝ),
      x ∈ Set.Icc 0 1 ∧ (∑ i, x i) = (g.1 : ℝ) ∧
      a ∈ Set.Icc 0 1 ∧ (∀ θ, ∑ i, a θ i = 1) ∧
      (∀ θ i j, a θ i * (U g x θ j - U g x θ i) ≤ e) ∧
      ∀ i j, 0 < x i → x j < 1 →
        G g a j - e * x j ≤ G g a i - e * x i := by
  classical
  letI : Nonempty (T g) := ⟨⟨0, hg.1⟩⟩
  let w (x : T g → ℝ) (θ : H g) (i : T g) := Real.exp (U g x θ i / e)
  let D (x : T g → ℝ) (θ : H g) := ∑ i, w x θ i
  let a (x : T g → ℝ) (θ : H g) (i : T g) := w x θ i / D x θ
  let F (x : T g → ℝ) (i : T g) := G g (a x) i - e * x i
  have wp (x θ i) : 0 < w x θ i := Real.exp_pos _
  have dp (x θ) : 0 < D x θ :=
    Finset.sum_pos (fun i _ => wp x θ i) Finset.univ_nonempty
  have ws (x θ i) : w x θ i ≤ D x θ :=
    Finset.single_le_sum (f := w x θ) (fun j _ => (wp x θ j).le) (Finset.mem_univ i)
  have row (x θ) : ∑ i, a x θ i = 1 := by
    simp only [a, ← Finset.sum_div]
    exact div_self (dp x θ).ne'
  have prior (θ : H g) : 0 ≤ (g.prior θ : ℝ) := by
    exact_mod_cast (hg.2.2.2.2 θ).1
  have delta (i : T g) :
      0 ≤ ((g.defenderPayoff i).2 - (g.defenderPayoff i).1 : ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast hg.2.2.2.1 i
  have dec (x y : T g → ℝ) (θ : H g) (i : T g) (h : x i ≤ y i) :
      w y θ i ≤ w x θ i := by
    have h' : ((g.attackerPayoff θ i).2 : ℝ) ≤ (g.attackerPayoff θ i).1 := by
      exact_mod_cast (hg.2.2.2.2 θ).2.2 i
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ he.le
    unfold U
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have cw (θ : H g) (i : T g) : Continuous fun x => w x θ i := by
    unfold w U
    fun_prop
  have cd (θ : H g) : Continuous fun x => D x θ := by
    unfold D
    exact continuous_finsetSum _ (fun i _ => cw θ i)
  have ca (θ : H g) (i : T g) : Continuous fun x => a x θ i :=
    (cw θ i).div (cd θ) (fun x => (dp x θ).ne')
  have cf (i : T g) : Continuous fun x => F x i := by
    unfold F G M
    fun_prop
  have mono (x y : T g → ℝ) (h : x ≤ y) (i : T g) (hi : x i = y i) :
      F x i ≤ F y i := by
    apply sub_le_sub _ (by rw [hi])
    apply mul_le_mul_of_nonneg_right _ (delta i)
    apply Finset.sum_le_sum
    intro θ _
    apply mul_le_mul_of_nonneg_left _ (prior θ)
    have hw : w x θ i = w y θ i := by simp [w, U, hi]
    unfold a
    rw [hw]
    exact div_le_div_of_nonneg_left (wp y θ i).le (dp y θ)
      (Finset.sum_le_sum fun j _ => dec x y θ j (h j))
  have drop (x y : T g → ℝ) (h : ∃ i, y i < x i) :
      ∃ i, y i < x i ∧ F x i < F y i := by
    let s := Finset.univ.filter (fun i => y i < x i)
    obtain ⟨t, ht⟩ := h
    have hts : t ∈ s := by simp [s, ht]
    have share (θ : H g) : ∑ i ∈ s, a x θ i ≤ ∑ i ∈ s, a y θ i := by
      by_cases hD : D y θ ≤ D x θ
      · apply Finset.sum_le_sum
        intro i hi
        have hxy := (Finset.mem_filter.mp hi).2
        exact (div_le_div_of_nonneg_right (dec y x θ i hxy.le) (dp x θ).le).trans
          (div_le_div_of_nonneg_left (wp y θ i).le (dp y θ) hD)
      · have hc : ∑ i ∈ sᶜ, a y θ i ≤ ∑ i ∈ sᶜ, a x θ i := by
          apply Finset.sum_le_sum
          intro i hi
          have hxy : x i ≤ y i := by simpa [s] using hi
          exact (div_le_div_of_nonneg_right (dec x y θ i hxy) (dp y θ).le).trans
            (div_le_div_of_nonneg_left (wp x θ i).le (dp x θ) (le_of_not_ge hD))
        have hx := Finset.sum_add_sum_compl s (a x θ)
        have hy := Finset.sum_add_sum_compl s (a y θ)
        rw [row] at hx hy
        linarith
    have rearrange (b : H g → T g → ℝ) :
        ∑ i ∈ s, M g b i = ∑ θ, (g.prior θ : ℝ) * ∑ i ∈ s, b θ i := by
      unfold M
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    have hm : ∑ i ∈ s, M g (a x) i ≤ ∑ i ∈ s, M g (a y) i := by
      rw [rearrange, rearrange]
      exact Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (share θ) (prior θ)
    by_contra! hh
    have lt (i) (hi : i ∈ s) : M g (a y) i < M g (a x) i := by
      have hxy := (Finset.mem_filter.mp hi).2
      by_contra! hm'
      have hG : G g (a x) i ≤ G g (a y) i :=
        mul_le_mul_of_nonneg_right hm' (delta i)
      have hF := hh i hxy
      unfold F at hF
      linarith [mul_lt_mul_of_pos_left hxy he]
    exact hm.not_gt (Finset.sum_lt_sum (fun i hi => (lt i hi).le) ⟨t, hts, lt t hts⟩)
  have hn : (g.1 : ℝ) ≤ Fintype.card (T g) := by
    simpa [T] using (show (g.1 : ℝ) ≤ g.numTargets by exact_mod_cast hg.2.1)
  obtain ⟨x, hx, hs, hd⟩ := clearing F cf mono drop g.1 (by positivity) hn
  refine ⟨x, a x, hx, hs, ⟨?_, ?_⟩, row x, ?_, hd⟩
  · exact fun θ i => (div_pos (wp x θ i) (dp x θ)).le
  · exact fun θ i => (div_le_one (dp x θ)).mpr (ws x θ i)
  · intro θ i j
    let r := (U g x θ j - U g x θ i) / e
    have hr : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hw : r * w x θ i ≤ D x θ := by
      calc
        _ ≤ Real.exp r * w x θ i := mul_le_mul_of_nonneg_right hr (wp x θ i).le
        _ = w x θ j := by
          unfold w
          rw [← Real.exp_add]
          congr 1
          unfold r
          ring
        _ ≤ D x θ := ws x θ j
    have hq : w x θ i * (U g x θ j - U g x θ i) / e ≤ D x θ := by
      rw [mul_div_assoc, mul_comm]
      exact hw
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (dp x θ), mul_comm e]
    exact (div_le_iff₀ he).mp hq

private def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem real_solution (g : GameInput) (hg : g.Valid) :
    ∃ (x : T g → ℝ) (a : H g → T g → ℝ),
      x ∈ Set.Icc 0 1 ∧ (∑ i, x i) = (g.1 : ℝ) ∧
      a ∈ Set.Icc 0 1 ∧ (∀ θ, ∑ i, a θ i = 1) ∧
      (∀ θ i j, 0 < a θ i → U g x θ j ≤ U g x θ i) ∧
      ∀ i j, 0 < x i → x j < 1 → G g a j ≤ G g a i := by
  classical
  choose x a h using fun n => smooth g hg (eps n) (by unfold eps; positivity)
  have mem (n : ℕ) :
      (x n, a n) ∈ Set.Icc (0 : T g → ℝ) 1 ×ˢ Set.Icc (0 : H g → T g → ℝ) 1 :=
    ⟨(h n).1, (h n).2.2.1⟩
  obtain ⟨⟨c, b⟩, ⟨hc, hb⟩, φ, hφ, ht⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq mem
  have tx : Tendsto (fun n => x (φ n)) atTop (𝓝 c) :=
    (continuous_fst.tendsto (c, b)).comp ht
  have ta : Tendsto (fun n => a (φ n)) atTop (𝓝 b) :=
    (continuous_snd.tendsto (c, b)).comp ht
  have te : Tendsto (fun n => eps (φ n)) atTop (𝓝 0) :=
    eps_lim.comp hφ.tendsto_atTop
  have xi (i : T g) : Tendsto (fun n => x (φ n) i) atTop (𝓝 (c i)) :=
    tendsto_pi_nhds.mp tx i
  have ai (θ : H g) (i : T g) :
      Tendsto (fun n => a (φ n) θ i) atTop (𝓝 (b θ i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ta θ) i
  have ui (θ : H g) (i : T g) :
      Tendsto (fun n => U g (x (φ n)) θ i) atTop (𝓝 (U g c θ i)) :=
    (show Continuous (fun v => U g v θ i) by unfold U; fun_prop).continuousAt.tendsto.comp tx
  have gi (i : T g) :
      Tendsto (fun n => G g (a (φ n)) i - eps (φ n) * x (φ n) i)
        atTop (𝓝 (G g b i)) := by
    have t : Tendsto (fun n => G g (a (φ n)) i) atTop (𝓝 (G g b i)) :=
      (show Continuous (fun v => G g v i) by unfold G M; fun_prop).continuousAt.tendsto.comp ta
    simpa using t.sub (te.mul (xi i))
  refine ⟨c, b, hc, ?_, hb, ?_, ?_, ?_⟩
  · have t : Tendsto (fun n => ∑ i, x (φ n) i) atTop (𝓝 (∑ i, c i)) :=
      (show Continuous (fun v : T g → ℝ => ∑ i, v i) by fun_prop).continuousAt.tendsto.comp tx
    apply tendsto_nhds_unique t
    have eq (n : ℕ) : ∑ i, x (φ n) i = (g.1 : ℝ) := (h (φ n)).2.1
    simp only [eq]
    exact tendsto_const_nhds
  · intro θ
    have t : Tendsto (fun n => ∑ i, a (φ n) θ i) atTop (𝓝 (∑ i, b θ i)) :=
      (show Continuous (fun v : H g → T g → ℝ => ∑ i, v θ i) by fun_prop).continuousAt.tendsto.comp ta
    apply tendsto_nhds_unique t
    have eq (n : ℕ) : ∑ i, a (φ n) θ i = 1 := (h (φ n)).2.2.2.1 θ
    simp only [eq]
    exact tendsto_const_nhds
  · intro θ i j hi
    have t := (ai θ i).mul ((ui θ j).sub (ui θ i))
    have le : b θ i * (U g c θ j - U g c θ i) ≤ 0 :=
      le_of_tendsto_of_tendsto t te
        (Eventually.of_forall fun n => (h (φ n)).2.2.2.2.1 θ i j)
    by_contra! hj
    exact (mul_pos hi (sub_pos.mpr hj)).not_ge le
  · intro i j hi hj
    apply le_of_tendsto_of_tendsto (gi j) (gi i)
    filter_upwards [(xi i).eventually (eventually_gt_nhds hi),
      (xi j).eventually (eventually_lt_nhds hj)] with n hni hnj
    exact (h (φ n)).2.2.2.2.2 i j hni hnj

private theorem projections :
    ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ,
      (∀ᶠ n in atTop, L n 1 = 1) ∧
      ∀ x y : ℝ, x ≤ y → ∀ᶠ n in atTop, L n x ≤ L n y := by
  classical
  have app (x : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
    choose q hq using fun n : ℕ =>
      exists_rat_btwn (show x < x + eps n by unfold eps; simp; positivity)
    refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => x + eps n) atTop (𝓝 x) from
        by simpa using (tendsto_const_nhds (x := x)).add eps_lim)
      (fun n => (hq n).1.le) (fun n => (hq n).2.le)⟩
  choose q hq using app
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let P (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ (fun i => q (b i) n)
  have lim (x : ℝ) : Tendsto (fun n => (P n x : ℝ)) atTop (𝓝 x) := by
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun r _ => Tendsto (fun n => (P n r : ℝ)) atTop (𝓝 r))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      simpa [P] using hq (b i)
    · simp
    · intro r s _ _ hr hs
      simpa only [map_add, Rat.cast_add] using hr.add hs
    · intro r s _ hs
      have eq (n : ℕ) : (P n (r • s) : ℝ) = (r : ℝ) * (P n s : ℝ) := by
        rw [(P n).map_smul r s]
        simp only [Rat.smul_def, Rat.cast_id, Rat.cast_mul]
      simp_rw [eq]
      simpa only [Rat.smul_def] using
        (tendsto_const_nhds (x := (r : ℝ))).mul hs
  have pos (x : ℝ) (hx : 0 < x) : ∀ᶠ n in atTop, 0 < P n x := by
    filter_upwards [(lim x).eventually (eventually_gt_nhds hx)] with n hn
    exact_mod_cast hn
  let L (n : ℕ) := (P n 1)⁻¹ • P n
  refine ⟨L, ?_, ?_⟩
  · filter_upwards [pos 1 zero_lt_one] with n hn
    change (P n 1)⁻¹ * P n 1 = 1
    exact inv_mul_cancel₀ hn.ne'
  · intro x y h
    rcases h.eq_or_lt with rfl | h'
    · exact Eventually.of_forall fun _ => le_rfl
    filter_upwards [pos 1 zero_lt_one, pos (y - x) (sub_pos.mpr h')] with n hn hp
    rw [map_sub] at hp
    change (P n 1)⁻¹ * P n x ≤ (P n 1)⁻¹ * P n y
    exact mul_le_mul_of_nonneg_left (sub_pos.mp hp).le (inv_pos.mpr hn).le

private theorem lookup {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD d = f i := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem rational_solution (g : GameInput) (hg : g.Valid) :
    ∃ e : EquilibriumOutput, g.IsBayesNash e := by
  classical
  obtain ⟨x, a, hx, hs, ha, hr, hu, hd⟩ := real_solution g hg
  obtain ⟨L, h1, ord⟩ := projections
  have bx : ∀ᶠ n in atTop, ∀ i, 0 ≤ L n (x i) ∧ L n (x i) ≤ 1 := by
    rw [eventually_all]
    intro i
    filter_upwards [h1, ord 0 _ (hx.1 i), ord _ 1 (hx.2 i)] with n ho hl hh
    simpa only [map_zero, ho] using And.intro hl hh
  have ba : ∀ᶠ n in atTop, ∀ θ i, 0 ≤ L n (a θ i) := by
    simp only [eventually_all]
    intro θ i
    filter_upwards [ord 0 _ (ha.1 θ i)] with n hn
    simpa only [map_zero] using hn
  have au : ∀ᶠ n in atTop, ∀ θ i j, 0 < L n (a θ i) →
      L n (U g x θ j) ≤ L n (U g x θ i) := by
    simp only [eventually_all]
    intro θ i j
    by_cases hi : 0 < a θ i
    · exact (ord _ _ (hu θ i j hi)).mono fun _ h _ => h
    · have hz : a θ i = 0 := le_antisymm (le_of_not_gt hi) (ha.1 θ i)
      exact Eventually.of_forall fun n h => by simp [hz] at h
  have dg : ∀ᶠ n in atTop, ∀ i j, 0 < L n (x i) → L n (x j) < 1 →
      L n (G g a j) ≤ L n (G g a i) := by
    simp only [eventually_all]
    intro i j
    by_cases hi : 0 < x i
    · by_cases hj : x j < 1
      · exact (ord _ _ (hd i j hi hj)).mono fun _ h _ _ => h
      · have hz : x j = 1 := le_antisymm (hx.2 j) (le_of_not_gt hj)
        filter_upwards [h1] with n hn
        intro _ h
        simp [hz, hn] at h
    · have hz : x i = 0 := le_antisymm (le_of_not_gt hi) (hx.1 i)
      exact Eventually.of_forall fun n h => by simp [hz] at h
  obtain ⟨n, ho, hc, hp, hu', hd'⟩ :=
    (h1.and (bx.and (ba.and (au.and dg)))).exists
  have ml (r : ℚ) (v : ℝ) : L n ((r : ℝ) * v) = r * L n v := by
    simpa only [Rat.smul_def, Rat.cast_id] using (L n).map_smul r v
  have mr (v : ℝ) (r : ℚ) : L n (v * (r : ℝ)) = L n v * r := by
    rw [mul_comm v, ml, mul_comm]
  have mc (r : ℚ) : L n (r : ℝ) = r := by simpa [ho] using ml r 1
  have ue (θ : H g) (i : T g) :
      L n (U g x θ i) =
        (let (u, v) := g.attackerPayoff θ i
         (1 - L n (x i)) * u + L n (x i) * v) := by
    unfold U
    cases g.attackerPayoff θ i
    simp only [map_add, mr, map_sub, ho]
  have ge (i : T g) :
      L n (G g a i) =
        (let (u, v) := g.defenderPayoff i
         (∑ θ, g.prior θ * L n (a θ i)) * (v - u)) := by
    unfold G M
    cases g.defenderPayoff i
    simp only [← Rat.cast_sub, mr, map_sum, ml]
  refine ⟨(List.ofFn (fun i => L n (x i)),
    List.ofFn (fun θ => List.ofFn (fun i => L n (a θ i)))), ?_⟩
  unfold GameInput.IsBayesNash
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lookup, ← map_sum, hs]
    simpa using mc (g.1 : ℚ)
  · intro i
    simpa only [lookup] using hc i
  · intro θ
    simp only [lookup]
    refine ⟨by simp, ?_, hp θ⟩
    rw [← map_sum, hr, ho]
  · intro θ i j
    simpa only [lookup, ue] using hu' θ i j
  · intro i j
    simpa only [lookup, ge] using hd' i j

end

private def readRat (z : ℕ) : ℚ :=
  ((z.unpair.1.unpair.1 : ℚ) - z.unpair.1.unpair.2) / z.unpair.2

private theorem readRat_surjective : Function.Surjective readRat := by
  intro q
  refine ⟨Nat.pair (Nat.pair q.num.toNat (-q.num).toNat) q.den, ?_⟩
  have h : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
  have hh := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hh
  simp only [readRat, Nat.unpair_pair, hh, Rat.num_div_den]

private def readVec {α : Type} (d : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | n + 1, z => d z.unpair.1 :: readVec d n z.unpair.2

private def readList {α : Type} (d : ℕ → α) (z : ℕ) : List α :=
  readVec d z.unpair.1 z.unpair.2

private theorem readList_surjective {α : Type} (d : ℕ → α)
    (hd : Function.Surjective d) : Function.Surjective (readList d) := by
  intro xs
  have aux (ys : List α) : ∃ z, readVec d ys.length z = ys := by
    induction ys with
    | nil => exact ⟨0, rfl⟩
    | cons y ys ih =>
      obtain ⟨u, hu⟩ := hd y
      obtain ⟨v, hv⟩ := ih
      exact ⟨Nat.pair u v, by simp [readVec, hu, hv]⟩
  obtain ⟨z, hz⟩ := aux xs
  exact ⟨Nat.pair xs.length z, by simp [readList, hz]⟩

def candidate (n : ℕ) : EquilibriumOutput :=
  (readList readRat n.unpair.1, readList (readList readRat) n.unpair.2)

theorem complete (g : GameInput) (hg : g.Valid) :
    ∃ n, g.IsBayesNash (candidate n) := by
  obtain ⟨⟨x, a⟩, h⟩ := rational_solution g hg
  have hs := readList_surjective readRat readRat_surjective
  obtain ⟨u, hu⟩ := hs x
  obtain ⟨v, hv⟩ := readList_surjective _ hs a
  refine ⟨Nat.pair u v, ?_⟩
  simpa only [candidate, Nat.unpair_pair, hu, hv] using h

end Construction

instance decValid (g : GameInput) : Decidable g.Valid := by
  unfold GameInput.Valid
  infer_instance

instance decEquilibrium (g : GameInput) (e : EquilibriumOutput) :
    Decidable (g.IsBayesNash e) := by
  dsimp only [GameInput.IsBayesNash]
  infer_instance

/-- Exact rational enumeration with a proved termination witness. -/
def solveBayesNash (g : GameInput) : EquilibriumOutput :=
  if hg : g.Valid then
    Construction.candidate (Nat.find (Construction.complete g hg))
  else ([], [])

/-- Every valid rational Bayesian simple security game admits an exact
rational-valued Bayes–Nash equilibrium computable by a total function. -/
theorem universal_rational_bayesNash :
    ∃ solve : GameInput → EquilibriumOutput,
      ∀ (g : GameInput), g.Valid → g.IsBayesNash (solve g) := by
  refine ⟨solveBayesNash, ?_⟩
  intro g hg
  rw [solveBayesNash, dif_pos hg]
  exact Nat.find_spec (Construction.complete g hg)

end BayesianSecurityGames
