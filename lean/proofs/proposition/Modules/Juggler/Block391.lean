import Juggler.Descent

namespace Juggler.Block391

private theorem checked1 : oddBlock 11 3203073 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3205121 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3207169 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3209217 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3203073 ≤ i) (hi : i < 3211265) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3207169
  ·
    by_cases cut1_2 : i < 3205121
    ·
      exact oddBlockSound 11 3203073 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3205121 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3209217
    ·
      exact oddBlockSound 11 3207169 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3209217 checked4 i (by omega) (by omega)

end Juggler.Block391
