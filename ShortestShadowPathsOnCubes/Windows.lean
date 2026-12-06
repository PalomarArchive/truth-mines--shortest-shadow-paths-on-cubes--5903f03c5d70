module

public import ShortestShadowPathsOnCubes.FinitePencils

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {Q R : ℝ → Set (Vertex d)}

theorem Trace.ordered {a b u v l} (h : Trace Q a b u v l) : a ≤ b := by
  induction h with
  | dwell hab _ => exact hab
  | pivot _ _ ha hb _ _ _ => exact ha.le.trans hb.le
  | join _ _ h k => exact h.trans k

theorem Trace.transfer {a b u v l} (h : Trace Q a b u v l)
    (eq : ∀ t, a ≤ t → t ≤ b → Q t = R t) : Trace R a b u v l := by
  induction h with
  | dwell hab h => exact .dwell hab (fun t h₁ h₂ => (eq t h₁ h₂).symm.trans (h t h₁ h₂))
  | pivot f τ ha hb left atτ right =>
    exact .pivot f τ ha hb
      (fun t h₁ h₂ => (eq t h₁ (h₂.le.trans hb.le)).symm.trans (left t h₁ h₂))
      ((eq τ ha.le hb.le).symm.trans atτ)
      (fun t h₁ h₂ => (eq t (ha.le.trans h₁.le) h₂).symm.trans (right t h₁ h₂))
  | join L H ih ih' =>
    exact .join (ih fun t ht ht' => eq t ht (ht'.trans H.ordered))
      (ih' fun t ht ht' => eq t (L.ordered.trans ht) ht')

theorem Trace.initial {a b u v l} (h : Trace Q a b u v l) : Q a = {u} := by
  induction h with
  | dwell hab h => exact h _ le_rfl hab
  | pivot _ _ ha _ h _ _ => exact h _ le_rfl ha
  | join _ _ h _ => exact h

theorem Trace.terminal {a b u v l} (h : Trace Q a b u v l) : Q b = {v} := by
  induction h with
  | dwell hab h => exact h _ hab le_rfl
  | pivot _ _ _ hb _ _ h => exact h _ hb le_rfl
  | join _ _ _ h => exact h

theorem crossing {S : Set (Vertex d)} {f g : Vertex d → ℝ} {a b : ℝ}
    {x y : Vertex d} {i : Fin d} (edge : Flip i x y) (hx : x ∈ S) (hy : y ∈ S)
    (ab : a ≤ b)
    (left : f y + a*g y < f x + a*g x) (right : f x+b*g x < f y+b*g y)
    (others : ∀ t, a ≤ t → t ≤ b → ∀ z ∈ S, z ≠ x → z ≠ y →
      f z+t*g z < max (f x+t*g x) (f y+t*g y)) :
    Trace (fun t => winners S (fun z => f z+t*g z)) a b x y [i] := by
  have dg : 0 < g y - g x := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab) h]
  let τ := (f x-f y)/(g y-g x)
  have atτ : τ*(g y-g x) = f x-f y := div_mul_cancel₀ _ (ne_of_gt dg)
  have ha : a < τ := (lt_div_iff₀ dg).mpr (by linarith only [left])
  have hb : τ < b := (div_lt_iff₀ dg).mpr (by linarith only [right])
  refine .pivot edge τ ha hb ?_ ?_ ?_
  · intro t ht hτ
    have lt : f y+t*g y < f x+t*g x := by nlinarith [mul_lt_mul_of_pos_right hτ dg]
    apply single_winner.mpr
    refine ⟨hx, fun z hz hzx => ?_⟩
    by_cases e : z = y
    · simpa [e] using lt
    · simpa only [max_eq_left lt.le] using others t ht (hτ.le.trans hb.le) z hz hzx e
  · have eq : f x+τ*g x = f y+τ*g y := by linarith only [atτ]
    have bound (z) (hz : z ∈ S) : f z+τ*g z ≤ f x+τ*g x := by
      by_cases e : z = x
      · simp [e]
      by_cases e' : z = y
      · simp [e', eq]
      · simpa only [← eq, max_self] using (others τ ha.le hb.le z hz e e').le
    ext z
    change (_ ∧ _) ↔ z = x ∨ z = y
    constructor
    · rintro ⟨hz,h⟩
      by_contra! hn
      have h' := others τ ha.le hb.le z hz hn.1 hn.2
      rw [← eq, max_self] at h'
      exact h'.not_ge (h x hx)
    · rintro (rfl | rfl)
      · exact ⟨hx, bound⟩
      · exact ⟨hy, fun z hz => (bound z hz).trans_eq eq⟩
  · intro t hτ ht
    have lt : f x+t*g x < f y+t*g y := by nlinarith [mul_lt_mul_of_pos_right hτ dg]
    apply single_winner.mpr
    refine ⟨hy, fun z hz hzy => ?_⟩
    by_cases e : z = x
    · simpa [e] using lt
    · simpa only [max_eq_right lt.le] using others t (ha.le.trans hτ.le) ht z hz e hzy

end ShortestShadowPathsOnCubes
