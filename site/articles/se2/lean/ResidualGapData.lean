import SE2Conjugate.ResidualGapBatch0
import SE2Conjugate.ResidualGapBatch1
import SE2Conjugate.ResidualGapBatch2
import SE2Conjugate.ResidualGapBatch3
import SE2Conjugate.ResidualGapBatch4
import SE2Conjugate.ResidualGapBatch5
import SE2Conjugate.ResidualGapBatch6
import SE2Conjugate.ResidualGapBatch7
namespace SE2Inverse.Trial.Chart.GapData
def recordedBatches : List (List (List GapWitness)) := [Batch0.recordedBlocks,Batch1.recordedBlocks,Batch2.recordedBlocks,Batch3.recordedBlocks,Batch4.recordedBlocks,Batch5.recordedBlocks,Batch6.recordedBlocks,Batch7.recordedBlocks]
theorem recorded_gap_witness_count : (recordedBatches.map (fun b => (b.map List.length).sum)).sum=6029 := by
  simp only [recordedBatches,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Batch0.recorded_gap_witness_count,Batch1.recorded_gap_witness_count,Batch2.recorded_gap_witness_count,Batch3.recorded_gap_witness_count,Batch4.recorded_gap_witness_count,Batch5.recorded_gap_witness_count,Batch6.recorded_gap_witness_count,Batch7.recorded_gap_witness_count]
  rfl
theorem recorded_gap_witnesses_pass : recordedBatches.all (fun bs => bs.all (fun b => b.all GapWitness.accept))=true := by
  simp only [recordedBatches,List.all_cons,List.all_nil,Batch0.recorded_gap_witnesses_pass,Batch1.recorded_gap_witnesses_pass,Batch2.recorded_gap_witnesses_pass,Batch3.recorded_gap_witnesses_pass,Batch4.recorded_gap_witnesses_pass,Batch5.recorded_gap_witnesses_pass,Batch6.recorded_gap_witnesses_pass,Batch7.recorded_gap_witnesses_pass,Bool.and_self]
end SE2Inverse.Trial.Chart.GapData
