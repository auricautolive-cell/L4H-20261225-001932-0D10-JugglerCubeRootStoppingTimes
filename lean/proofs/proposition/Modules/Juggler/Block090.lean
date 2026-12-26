import Juggler.Descent

namespace Juggler.Block090

private theorem checked1 : oddBlock 11 737281 = true := by decide +kernel
private theorem checked2 : oddBlock 11 739329 = true := by decide +kernel
private theorem checked3 : oddBlock 11 741377 = true := by decide +kernel
private theorem checked4 : oddBlock 11 743425 = true := by decide +kernel

theorem covered (i : Nat) (lo : 737281 ≤ i) (hi : i < 745473) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 741377
  ·
    by_cases cut1_2 : i < 739329
    ·
      exact oddBlockSound 11 737281 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 739329 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 743425
    ·
      exact oddBlockSound 11 741377 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 743425 checked4 i (by omega) (by omega)

end Juggler.Block090
