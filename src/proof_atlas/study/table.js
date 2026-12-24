if(data.mode==='linked')byId('condition').textContent='Article, Lean and geometry'
const table=document.createElement('table')
table.className='study_matrix'
byId('context').after(table)
add(table,'caption',data.table.caption)
const heading=table.createTHead().insertRow()
for(const title of data.table.columns)add(heading,'th',title).scope='col'
const body=table.createTBody()
const links=data.tableLinks
let lastCell
if(links){
  const host=byId('terms').children[links.term]
  const source=host.querySelector('pre')
  const back=add(host,'button','Return to table')
  source.before(back)
  back.hidden=true
  back.onclick=()=>lastCell.focus()
  const controls=source.parentElement.querySelectorAll('button[data-route]')
  for(const item of links.cells){
    item.open=()=>{
      const button=[...controls].find(el=>el.dataset.route===item.route)
      button.click()
      back.hidden=false
      const mark=source.querySelector('mark')
      mark.tabIndex=-1
      mark.focus()
      mark.scrollIntoView({block:'center'})
    }
  }
}
for(const [i,row] of data.table.rows.entries()){
  const tr=body.insertRow()
  add(tr,'th',row[0]).scope='row'
  for(let col=1;col<row.length;col++){
    const td=tr.insertCell()
    const item=links?.cells.find(cell=>cell.row===i+1 && cell.col===col)
    if(!item){
      td.textContent=row[col]
      continue
    }
    const button=add(td,'button',row[col])
    button.setAttribute('aria-label',[row[0],data.table.columns[col],row[col],'Inspect Lean statement'].join(', '))
    button.onclick=()=>{
      lastCell=button
      item.open()
    }
  }
}
