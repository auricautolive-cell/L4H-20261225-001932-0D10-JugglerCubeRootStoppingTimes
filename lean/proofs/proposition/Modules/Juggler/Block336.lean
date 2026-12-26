import Juggler.Descent

namespace Juggler.Block336

private theorem checked1 : oddBlock 11 2752513 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2754561 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2756609 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2758657 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2752513 ≤ i) (hi : i < 2760705) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2756609
  ·
    by_cases cut1_2 : i < 2754561
    ·
      exact oddBlockSound 11 2752513 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2754561 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2758657
    ·
      exact oddBlockSound 11 2756609 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2758657 checked4 i (by omega) (by omega)

end Juggler.Block336
