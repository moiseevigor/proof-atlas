// Everything a project may change in the reader is data in atlas.config.json (schema ProofAtlas/2). The rest of the reader is shared by every atlas.
async function load(){
 try{
  const data=await (await fetch('atlas.config.json')).json()
  if(data.schema!=='ProofAtlas/2'||!data.story?.length||!/^[a-z0-9-]{1,40}$/.test(data.key))throw Error('Unknown settings')
  return data
 }catch(error){
  document.body.inert=false
  document.getElementById('reader').textContent='This atlas cannot be opened: its atlas.config.json is missing or not in the ProofAtlas/2 form.'
  throw error
 }
}
export const config=await load()
export const {story,tour=[],steps={},notes={}}=config
// Where this atlas keeps its reviews in the browser.
export const storage='atlas-'+config.key+'-v1/'
