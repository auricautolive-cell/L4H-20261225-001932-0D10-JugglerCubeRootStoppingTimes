import Juggler.Descent

namespace Juggler.Block047

private theorem checked1 : oddBlock 11 385025 = true := by decide +kernel
private theorem checked2 : oddBlock 11 387073 = true := by decide +kernel
private theorem checked3 : oddBlock 11 389121 = true := by decide +kernel
private theorem checked4 : oddBlock 11 391169 = true := by decide +kernel

theorem covered (i : Nat) (lo : 385025 ≤ i) (hi : i < 393217) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 389121
  ·
    by_cases cut1_2 : i < 387073
    ·
      exact oddBlockSound 11 385025 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 387073 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 391169
    ·
      exact oddBlockSound 11 389121 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 391169 checked4 i (by omega) (by omega)

end Juggler.Block047
