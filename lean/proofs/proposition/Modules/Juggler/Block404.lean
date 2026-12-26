import Juggler.Descent

namespace Juggler.Block404

private theorem checked1 : oddBlock 11 3309569 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3311617 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3313665 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3315713 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3309569 ≤ i) (hi : i < 3317761) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3313665
  ·
    by_cases cut1_2 : i < 3311617
    ·
      exact oddBlockSound 11 3309569 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3311617 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3315713
    ·
      exact oddBlockSound 11 3313665 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3315713 checked4 i (by omega) (by omega)

end Juggler.Block404
