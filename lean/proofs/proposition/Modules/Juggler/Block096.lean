import Juggler.Descent

namespace Juggler.Block096

private theorem checked1 : oddBlock 11 786433 = true := by decide +kernel
private theorem checked2 : oddBlock 11 788481 = true := by decide +kernel
private theorem checked3 : oddBlock 11 790529 = true := by decide +kernel
private theorem checked4 : oddBlock 11 792577 = true := by decide +kernel

theorem covered (i : Nat) (lo : 786433 ≤ i) (hi : i < 794625) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 790529
  ·
    by_cases cut1_2 : i < 788481
    ·
      exact oddBlockSound 11 786433 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 788481 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 792577
    ·
      exact oddBlockSound 11 790529 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 792577 checked4 i (by omega) (by omega)

end Juggler.Block096
