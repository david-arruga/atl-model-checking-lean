import ATLWeakGames.OriginWeakGame

/-!
# Transport along a game isomorphism

A bijection preserving the game structure transports strategies and plays. Its inverse is
used in the proof rather than for searching the stored graph.
-/
namespace ATLWeakGames.GameTransport

variable {X Y : Type}

theorem winningAcc_forward (G : Game X) (H : Game Y) (e : X ≃ Y)
    (ho : ∀ x, G.arena.V_acc x ↔ H.arena.V_acc (e x))
    (he : ∀ x y, G.arena.E x y ↔ H.arena.E (e x) (e y))
    (hw : ∀ rho, G.win rho ↔ H.win (fun k => e (rho k))) (x : X)
    (hx : WinningRegionAcc G x) : WinningRegionAcc H (e x) := by
  obtain ⟨sigma, hs, hwins⟩ := hx
  let tau : MemorylessStrategy Y := fun y => e (sigma (e.symm y))
  refine ⟨tau, ?_, ?_⟩
  · intro y hy
    have hy' : G.arena.V_acc (e.symm y) := (ho _).mpr (by simpa using hy)
    have h := (he _ _).mp (hs _ hy')
    simpa only [e.apply_symm_apply] using h
  · intro rho hrho
    let eta : GamePlay X := fun k => e.symm (rho k)
    have hz : eta 0 = x := by
      dsimp [eta]
      rw [hrho.1, e.symm_apply_apply]
    have hc : playConsistentAcc G.arena sigma eta := by
      constructor
      · intro k
        apply (he _ _).mpr
        simpa only [eta, e.apply_symm_apply] using hrho.2.1 k
      · intro k hk
        have hk' : H.arena.V_acc (rho k) := by
          simpa only [eta, e.apply_symm_apply] using (ho _).mp hk
        have h := congrArg e.symm (hrho.2.2 k hk')
        simpa only [tau, e.symm_apply_apply] using h
    have h := (hw eta).mp (hwins eta ⟨hz, hc⟩)
    simpa only [eta, e.apply_symm_apply] using h

theorem winningAcc_iff (G : Game X) (H : Game Y) (e : X ≃ Y)
    (ho : ∀ x, G.arena.V_acc x ↔ H.arena.V_acc (e x))
    (he : ∀ x y, G.arena.E x y ↔ H.arena.E (e x) (e y))
    (hw : ∀ rho, G.win rho ↔ H.win (fun k => e (rho k))) (x : X) :
    WinningRegionAcc G x ↔ WinningRegionAcc H (e x) := by
  constructor
  · exact winningAcc_forward G H e ho he hw x
  · intro hx
    have ho' : ∀ y, H.arena.V_acc y ↔ G.arena.V_acc (e.symm y) := by
      intro y
      simpa only [e.apply_symm_apply] using (ho (e.symm y)).symm
    have he' : ∀ y z, H.arena.E y z ↔ G.arena.E (e.symm y) (e.symm z) := by
      intro y z
      simpa only [e.apply_symm_apply] using (he (e.symm y) (e.symm z)).symm
    have hw' : ∀ rho, H.win rho ↔ G.win (fun k => e.symm (rho k)) := by
      intro rho
      simpa only [e.apply_symm_apply] using (hw (fun k => e.symm (rho k))).symm
    have h := winningAcc_forward H G e.symm ho' he' hw' (e x) hx
    simpa only [e.symm_apply_apply] using h

end ATLWeakGames.GameTransport
