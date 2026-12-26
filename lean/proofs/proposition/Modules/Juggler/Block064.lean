import Juggler.Descent

namespace Juggler.Block064

private theorem checked1 : oddBlock 11 524289 = true := by decide +kernel
private theorem checked2 : oddBlock 11 526337 = true := by decide +kernel
private theorem checked3 : oddBlock 11 528385 = true := by decide +kernel
private theorem checked4 : oddBlock 11 530433 = true := by decide +kernel

theorem covered (i : Nat) (lo : 524289 ≤ i) (hi : i < 532481) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 528385
  ·
    by_cases cut1_2 : i < 526337
    ·
      exact oddBlockSound 11 524289 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 526337 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 530433
    ·
      exact oddBlockSound 11 528385 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 530433 checked4 i (by omega) (by omega)

end Juggler.Block064
