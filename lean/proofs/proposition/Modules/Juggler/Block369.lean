import Juggler.Descent

namespace Juggler.Block369

private theorem checked1 : oddBlock 11 3022849 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3024897 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3026945 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3028993 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3022849 ≤ i) (hi : i < 3031041) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3026945
  ·
    by_cases cut1_2 : i < 3024897
    ·
      exact oddBlockSound 11 3022849 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3024897 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3028993
    ·
      exact oddBlockSound 11 3026945 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3028993 checked4 i (by omega) (by omega)

end Juggler.Block369
