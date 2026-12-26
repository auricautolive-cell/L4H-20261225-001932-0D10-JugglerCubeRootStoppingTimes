import Juggler.Descent

namespace Juggler.Block022

private theorem checked1 : oddBlock 11 180225 = true := by decide +kernel
private theorem checked2 : oddBlock 11 182273 = true := by decide +kernel
private theorem checked3 : oddBlock 11 184321 = true := by decide +kernel
private theorem checked4 : oddBlock 11 186369 = true := by decide +kernel

theorem covered (i : Nat) (lo : 180225 ≤ i) (hi : i < 188417) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 184321
  ·
    by_cases cut1_2 : i < 182273
    ·
      exact oddBlockSound 11 180225 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 182273 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 186369
    ·
      exact oddBlockSound 11 184321 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 186369 checked4 i (by omega) (by omega)

end Juggler.Block022
