import Juggler.Descent

namespace Juggler.Block334

private theorem checked1 : oddBlock 11 2736129 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2738177 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2740225 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2742273 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2736129 ≤ i) (hi : i < 2744321) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2740225
  ·
    by_cases cut1_2 : i < 2738177
    ·
      exact oddBlockSound 11 2736129 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2738177 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2742273
    ·
      exact oddBlockSound 11 2740225 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2742273 checked4 i (by omega) (by omega)

end Juggler.Block334
