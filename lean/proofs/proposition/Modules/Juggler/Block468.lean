import Juggler.Descent

namespace Juggler.Block468

private theorem checked1 : oddBlock 11 3833857 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3835905 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3837953 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3840001 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3833857 ≤ i) (hi : i < 3842049) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3837953
  ·
    by_cases cut1_2 : i < 3835905
    ·
      exact oddBlockSound 11 3833857 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3835905 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3840001
    ·
      exact oddBlockSound 11 3837953 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3840001 checked4 i (by omega) (by omega)

end Juggler.Block468
