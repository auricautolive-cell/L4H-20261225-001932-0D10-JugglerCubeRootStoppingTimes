import Juggler.Descent

namespace Juggler.Block467

private theorem checked1 : oddBlock 11 3825665 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3827713 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3829761 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3831809 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3825665 ≤ i) (hi : i < 3833857) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3829761
  ·
    by_cases cut1_2 : i < 3827713
    ·
      exact oddBlockSound 11 3825665 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3827713 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3831809
    ·
      exact oddBlockSound 11 3829761 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3831809 checked4 i (by omega) (by omega)

end Juggler.Block467
