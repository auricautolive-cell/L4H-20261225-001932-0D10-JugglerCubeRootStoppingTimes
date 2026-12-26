import Juggler.Descent

namespace Juggler.Block422

private theorem checked1 : oddBlock 11 3457025 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3459073 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3461121 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3463169 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3457025 ≤ i) (hi : i < 3465217) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3461121
  ·
    by_cases cut1_2 : i < 3459073
    ·
      exact oddBlockSound 11 3457025 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3459073 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3463169
    ·
      exact oddBlockSound 11 3461121 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3463169 checked4 i (by omega) (by omega)

end Juggler.Block422
