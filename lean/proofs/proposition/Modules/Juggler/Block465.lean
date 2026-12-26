import Juggler.Descent

namespace Juggler.Block465

private theorem checked1 : oddBlock 11 3809281 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3811329 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3813377 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3815425 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3809281 ≤ i) (hi : i < 3817473) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3813377
  ·
    by_cases cut1_2 : i < 3811329
    ·
      exact oddBlockSound 11 3809281 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3811329 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3815425
    ·
      exact oddBlockSound 11 3813377 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3815425 checked4 i (by omega) (by omega)

end Juggler.Block465
