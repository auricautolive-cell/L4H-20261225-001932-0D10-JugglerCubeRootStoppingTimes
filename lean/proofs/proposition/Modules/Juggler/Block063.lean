import Juggler.Descent

namespace Juggler.Block063

private theorem checked1 : oddBlock 11 516097 = true := by decide +kernel
private theorem checked2 : oddBlock 11 518145 = true := by decide +kernel
private theorem checked3 : oddBlock 11 520193 = true := by decide +kernel
private theorem checked4 : oddBlock 11 522241 = true := by decide +kernel

theorem covered (i : Nat) (lo : 516097 ≤ i) (hi : i < 524289) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 520193
  ·
    by_cases cut1_2 : i < 518145
    ·
      exact oddBlockSound 11 516097 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 518145 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 522241
    ·
      exact oddBlockSound 11 520193 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 522241 checked4 i (by omega) (by omega)

end Juggler.Block063
